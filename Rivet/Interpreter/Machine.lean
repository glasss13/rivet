module
public import Rivet.Interpreter.Memory
public import Rivet.Interpreter.Files
public import Rivet.Interpreter.Decode
@[expose] public section
namespace Rivet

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

-- Successful writes make progress on nonempty buffers.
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

-- Convert to an array once per read so lookups take constant time.
def mmapFits (size : Nat) (offset base : BitVec 64) : Bool :=
  0 < size && (offset &&& 4095#64) == 0#64 && 4096 ≤ base.toNat && base.toNat % 4096 == 0 &&
    base.toNat + size ≤ 2^63

def mmapReturns (kernel : Kernel) (fixed : Bool) (base : BitVec 64) (size : Nat) (offset returned : BitVec 64) :
    Bool :=
  syscallError returned ||
    (mmapFits size offset returned &&
      if fixed then returned == base else permits kernel (· == .unmapped) returned size)

def MachineState.writeRegister (state : MachineState) (register : Reg) (value : BitVec 64) : MachineState :=
  { state with registers := fun otherRegister =>
      if otherRegister = register then value else state.registers otherRegister }

@[no_expose, irreducible] def Address.evaluate (address : Address) (registers : Reg → BitVec 64) : BitVec 64 :=
  (if address.fs then registers .fsBase else 0) + (address.base.map registers).getD 0 +
    (address.index.map registers).getD 0 * BitVec.ofNat 64 address.scale.value +
    BitVec.ofInt 64 address.displacement

def MachineState.writeMemory (state : MachineState) (address : BitVec 64) (width : Width)
    (value : BitVec n) : MachineState :=
  { state with memory := state.memory.storeBytes address width.bytes (littleEndianAt value address) }

@[irreducible] private def MachineState.readOperand64 (state : MachineState) : Operand → BitVec 64
  | .reg8 register => ((state.registers register.parent >>> register.offset).setWidth 8).setWidth 64
  | .reg16 register => ((state.registers register.parent).setWidth 16).setWidth 64
  | .reg32 register => ((state.registers register.parent).setWidth 32).setWidth 64
  | .reg64 register => state.registers register
  | .memory width address => (readLittleEndian state.memory (address.evaluate state.registers) width.bytes).setWidth 64
  | .immediate value => BitVec.ofInt 64 value

@[irreducible] private def MachineState.writeOperand64 (state : MachineState) (operand : Operand) (value : BitVec 64) : MachineState :=
  match operand with
  | .reg8 register => state.writeRegister register.parent
      ((state.registers register.parent &&& ~~~(255#64 <<< register.offset)) |||
        ((value.setWidth 8).setWidth 64 <<< register.offset))
  | .reg16 register => state.writeRegister register.parent
      ((state.registers register.parent &&& ~~~(65535#64)) ||| ((value.setWidth 16).setWidth 64))
  | .reg32 register => state.writeRegister register.parent ((value.setWidth 32).setWidth 64)
  | .reg64 register => state.writeRegister register value
  | .memory width address => state.writeMemory (address.evaluate state.registers) width value
  | .immediate _ => state

@[no_expose, irreducible] def MachineState.readOperand (state : MachineState) (width : Width) (operand : Operand) :
    BitVec width.bits :=
  (state.readOperand64 operand).setWidth width.bits

@[no_expose, irreducible] def MachineState.writeOperand (state : MachineState) (width : Width) (operand : Operand)
    (value : BitVec width.bits) : MachineState :=
  state.writeOperand64 operand (value.setWidth 64)

@[no_expose, irreducible] def MachineState.canRead (state : MachineState) : Operand → Bool
  | .memory width address => permits state.kernel Access.readable (address.evaluate state.registers) width.bytes
  | _ => true

@[no_expose, irreducible] def MachineState.canWrite (state : MachineState) : Operand → Bool
  | .memory width address => permits state.kernel Access.writable (address.evaluate state.registers) width.bytes
  | .immediate _ => false
  | _ => true

def XmmOp.result (operation : XmmOp) (destination source : BitVec 128) : BitVec 128 :=
  match operation with
  | .xorps => destination ^^^ source
  | .punpcklbw =>
    let pair (index : Nat) := source.extractLsb' (8 * index) 8 ++ destination.extractLsb' (8 * index) 8
    pair 7 ++ pair 6 ++ pair 5 ++ pair 4 ++ pair 3 ++ pair 2 ++ pair 1 ++ pair 0
  | .pshufd order =>
    let lane (index : Nat) := source.extractLsb' (32 * (order.toNat / 4^index % 4)) 32
    lane 3 ++ lane 2 ++ lane 1 ++ lane 0
  | .pshuflw order =>
    let lane (index : Nat) := source.extractLsb' (16 * (order.toNat / 4^index % 4)) 16
    source.extractLsb' 64 64 ++ lane 3 ++ lane 2 ++ lane 1 ++ lane 0

def Condition.holds (condition : Condition) (state : MachineState) : Bool :=
  match condition with
  | .equal => state.zeroFlag
  | .notEqual => !state.zeroFlag
  | .below => state.carryFlag
  | .aboveOrEqual => !state.carryFlag
  | .belowOrEqual => state.carryFlag || state.zeroFlag
  | .above => !state.carryFlag && !state.zeroFlag
  | .sign => state.signFlag
  | .notSign => !state.signFlag
  | .less => state.signFlag != state.overflowFlag
  | .greaterOrEqual => state.signFlag == state.overflowFlag
  | .lessOrEqual => state.signFlag != state.overflowFlag || state.zeroFlag
  | .greater => state.signFlag == state.overflowFlag && !state.zeroFlag
  | .overflow => state.overflowFlag
  | .notOverflow => !state.overflowFlag

def MachineState.code (state : MachineState) : Code := fun address =>
  if (state.kernel.access address).executable then some (state.memory address) else none

abbrev MachineState.returnAddress (state : MachineState) : BitVec 64 :=
  readLittleEndian state.memory (state.registers .rsp) 8

end Rivet
