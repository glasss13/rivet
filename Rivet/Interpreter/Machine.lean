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

def readPath (memory : Memory) (pointer : BitVec 64) : Path :=
  (readSlice memory pointer 4096).takeWhile (· != 0)

def MachineState.writeRegister (state : MachineState) (register : Reg) (value : BitVec 64) : MachineState :=
  { state with registers := fun otherRegister =>
      if otherRegister = register then value else state.registers otherRegister }

def MachineState.writeMemory (state : MachineState) (address : BitVec 64)
    (value : BitVec 64) : MachineState :=
  { state with memory := state.memory.storeBytes address 8 (littleEndianAt value address) }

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
