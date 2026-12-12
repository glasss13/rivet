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

-- Every launch of `lz4 -q -c`, with any environment but `LZ4_CLEVEL`, any stdin and stdout, and room
-- on the stack, ends: lz4 exits 0 having written to stdout one frame whose content is all of stdin,
-- or it exits with another code. The launch has no vDSO (`Auxv.noVdso`). On its success path lz4
-- goes 1,552 bytes below its entry stack pointer; Linux maps at least 128 KiB of stack.
def Compresses : Prop :=
  ∀ (env : List (List (Fin 256))) (stack : Region) (s : MachineState),
    Starts Lz4.file Lz4.layout arguments env stack s → NoLevel env →
    stack.base + 16384 ≤ (s.registers .rsp).toNat →
    Block s .all (fun t =>
      (t.status = .exited 0#8 ∧
        ∃ frame, decodeFrame frame = some (s.files 0#32).unread ∧ t.files 1#32 = (s.files 1#32).put frame) ∨
      ∃ code, t.status = .exited code ∧ code ≠ 0#8)

end Lz4Cli
