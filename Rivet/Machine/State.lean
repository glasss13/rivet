module
public import Rivet.Machine.Memory
public import Rivet.Machine.Files
public import X86.Base.Size
@[expose] public section
namespace Rivet

inductive Reg where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | fsBase
  deriving DecidableEq

inductive Xmm where
  | xmm0 | xmm1 | xmm2 | xmm3 | xmm4 | xmm5 | xmm6 | xmm7
  | xmm8 | xmm9 | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq

abbrev Internal.xmmBytes : Nat := 16

abbrev Code := BitVec 64 → Option (Fin 256)

def Code.ofBytes (base : BitVec 64) (bytes : List (Fin 256)) : Code := fun address =>
  if base.toNat ≤ address.toNat then bytes[address.toNat - base.toNat]? else none


inductive ExecutionStatus where
  | running (address : BitVec 64)
  | exited (code : BitVec 8)
  | fault
  deriving DecidableEq

structure MachineState where
  registers : Reg → BitVec 64
  xmmRegisters : Xmm → BitVec 128
  signFlag : Bool
  zeroFlag : Bool
  carryFlag : Bool
  overflowFlag : Bool
  memory : Memory
  kernel : Kernel
  files : FileSystem
  status : ExecutionStatus

def syscallError (returned : BitVec 64) : Bool :=
  0xfffffffffffff001#64 ≤ returned && (returned != 0xffffffffffffffda#64 && returned != 0xfffffffffffffffc#64)

def FileSystem.matchesStat (fs : FileSystem) (fd : BitVec 32) (buffer : BitVec 64) (bytes : Memory) : Bool :=
  match fs.descriptors fd with
  | none => false
  | some d =>
    let kind := readLittleEndian bytes (buffer + 24#64) 4 &&& 0xf000#32
    match fs.contents d.file with
    | .regular data => kind == 0x8000#32 && (readLittleEndian bytes (buffer + 48#64) 8).toInt == (data.length : Int)
    | .stream .. => kind != 0x8000#32
    | .pipe .. => kind == 0x1000#32

def readPath (memory : Memory) (pointer : BitVec 64) : Path :=
  (readSlice memory pointer 4096).takeWhile (· != 0)

def iovecs (memory : Memory) (iov : BitVec 64) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | count + 1 => (readLittleEndian memory iov 8, (readLittleEndian memory (iov + 8#64) 8).toNat) ::
      iovecs memory (iov + 16#64) count

def readSlices (memory : Memory) : List (BitVec 64 × Nat) → Nat → List (Fin 256)
  | [], _ => []
  | [(buffer, length)], remaining => readSlice memory buffer (min length remaining)
  | (buffer, length) :: rest, remaining =>
    let taken := min length remaining
    readSlice memory buffer taken ++ readSlices memory rest (remaining - taken)

def storeSlices (memory : Memory) (bytes : List (Fin 256)) : List (BitVec 64 × Nat) → Memory
  | [] => memory
  | (buffer, length) :: rest =>
    storeSlices (memory.storeBytes buffer length (bytesAt (bytes.take length) buffer memory))
      (bytes.drop length) rest

def MachineState.writeRegister (state : MachineState) (register : Reg) (value : BitVec 64) : MachineState :=
  { state with registers := fun otherRegister =>
      if otherRegister = register then value else state.registers otherRegister }

inductive Width where
  | byte | word | dword | qword
  deriving DecidableEq

abbrev Width.size : Width → X86.Size
  | .byte => .b8 | .word => .b16 | .dword => .b32 | .qword => .b64

@[simp] abbrev Width.bits (w : Width) := w.size.bits
@[simp] abbrev Width.bytes (w : Width) := w.size.bytes

def MachineState.writeMemory (state : MachineState) (address : BitVec 64) (width : Width)
    (value : BitVec n) : MachineState :=
  { state with memory := state.memory.storeBytes address width.bytes (littleEndianAt value address) }

def MachineState.code (state : MachineState) : Code := fun address =>
  if (state.kernel.access address).executable then some (state.memory address) else none

abbrev MachineState.returnAddress (state : MachineState) : BitVec 64 :=
  readLittleEndian state.memory (state.registers .rsp) 8

end Rivet
