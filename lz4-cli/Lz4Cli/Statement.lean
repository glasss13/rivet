module
public import Lz4Image
public import Lz4Cli.Frame
@[expose] public section
namespace Lz4Cli
open Rivet

def bytes (text : String) : List (Fin 256) := text.toUTF8.toList.map fun byte => Fin.ofNat 256 byte.toNat

-- `lz4 -q -c`: compress stdin to stdout, quietly. The program's name is `lz4`: named `unlz4` or
-- `lz4cat`, the same program decompresses.
def arguments : List (List (Fin 256)) := ["lz4", "-q", "-c"].map bytes

-- No `LZ4_CLEVEL`, which chooses another compressor. musl's `getenv` takes the first entry that starts
-- with the name and `=`.
def NoLevel (env : List (List (Fin 256))) : Prop := ∀ entry ∈ env, ¬ bytes "LZ4_CLEVEL=" <+: entry

-- In this image musl's __stdout_FILE is at 0x439a40. ferror tests bit 5 of its flags.
def stdoutError (s : MachineState) : Bool :=
  (s.memory 0x439a40#64).val.testBit 5

-- wbase (+0x38) and wpos (+0x28) delimit exactly the bytes still in stdout's buffer.
-- The initial buf and buf_size fields in the pinned image are 0x43baa8 and 1024.
def Buffered (m : MachineState) (pending : List Byte) : Prop :=
  stdoutError m = false ∧ pending.length ≤ 1024 ∧
  readBytes m.memory 0x439a78#64 8 = 0x43baa8#64 ∧
  readBytes m.memory 0x439a68#64 8 = 0x43baa8#64 + BitVec.ofNat 64 pending.length ∧
  readSlice m.memory 0x43baa8#64 pending.length = pending

-- Stop just before the syscall in __stdio_write. Its iovecs must offer the entire
-- remaining suffix on fd 1, including on retries after a short write.
def Offers (w : MachineState) (pending : List Byte) : Prop :=
  let count := (w.registers .rdx).toNat
  let slices := iovecs w.memory (w.registers .rsi) count
  w.status = .running 0x42dcd4#64 ∧ InstructionAt w.code 0x42dcd4#64 2 .syscall ∧
  w.registers .rax = 20#64 ∧ (w.registers .rdi).setWidth 32 = 1#32 ∧
  count ≤ 1024 ∧ (slices.map Prod.snd).sum = pending.length ∧
  readSlices w.memory slices pending.length = pending

-- Phase 2. From main's successful return, follow the actual final writev steps.
-- Each positive return consumes that many bytes. Only an error on this very step
-- permits a truncated frame, and musl must then set F_ERR and still exit zero.
def Flush (m : MachineState) (pending : List Byte) : Prop :=
  match pending with
  | [] => Block m .all (fun t =>
      t.status = .exited 0#8 ∧ t.files 1#32 = m.files 1#32 ∧ stdoutError t = false)
  | b :: bs => Block m .all (fun w =>
      w.files 1#32 = m.files 1#32 ∧ stdoutError w = false ∧ Offers w (b :: bs) ∧
      ∀ choice, let r := step w choice
        r.status = .running 0x42dcd6#64 ∧
        if syscallError (r.registers .rax) then
          Block r .all (fun t =>
            t.status = .exited 0#8 ∧ t.files 1#32 = w.files 1#32 ∧ stdoutError t = true)
        else
          ∃ n, (r.registers .rax).toNat = n + 1 ∧ n ≤ bs.length ∧
            r.files 1#32 = (w.files 1#32).put (b :: bs.take n) ∧ Flush r (bs.drop n))
termination_by pending.length
decreasing_by simp; omega

-- Phase 1. The instruction after musl's call to main, before it passes eax to exit.
-- Fix the whole frame here, before any choice about the final flush is made.
def Returned (s m : MachineState) : Prop :=
  m.status = .running 0x425c3c#64 ∧ (m.registers .rax).setWidth 32 = 0#32 ∧
  ∃ sent pending, m.files 1#32 = (s.files 1#32).put sent ∧ Buffered m pending ∧
    decodeFrame (sent ++ pending) = some (s.files 0#32).unread ∧ Flush m pending

-- A nonzero exit still discharges the error path. Every successful run must pass
-- through Returned, including runs where the final flush will fail.
def Compresses : Prop :=
  ∀ (env : List (List (Fin 256))) (stack : Region) (s : MachineState),
    Starts Lz4.file Lz4.layout arguments env stack s → NoLevel env →
    stack.base + 16384 ≤ (s.registers .rsp).toNat →
    Block s .all (fun m =>
      Returned s m ∨ ∃ code, m.status = .exited code ∧ code ≠ 0#8)

end Lz4Cli
