module
public import Rivet.Machine.Memory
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
  stdout : List (Fin 256)
  status : ExecutionStatus

def MachineState.writeRegister (state : MachineState) (register : Reg) (value : BitVec 64) : MachineState :=
  { state with registers := fun otherRegister =>
      if otherRegister = register then value else state.registers otherRegister }

def MachineState.writeMemory (state : MachineState) (address : BitVec 64)
    (value : BitVec 64) : MachineState :=
  { state with memory := state.memory.storeBytes address 8 (littleEndianAt value address) }

def MachineState.code (state : MachineState) : Code := fun address =>
  if (state.kernel.access address).executable then some (state.memory address) else none

abbrev MachineState.returnAddress (state : MachineState) : BitVec 64 :=
  readLittleEndian state.memory (state.registers .rsp) 8

end Rivet
