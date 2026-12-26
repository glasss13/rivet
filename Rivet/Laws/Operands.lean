module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.SimpSet
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Memory
@[expose] public section
namespace Rivet.Internal
open MachineState Address

attribute [rivet] MachineState.canRead MachineState.canWrite

@[rivet] theorem MachineState.readOperand_reg8 (state : MachineState) (register : Reg8) :
    state.readOperand .byte (.reg8 register) = (state.registers register.parent >>> register.offset).setWidth 8 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_reg16 (state : MachineState) (register : Reg16) :
    state.readOperand .word (.reg16 register) = (state.registers register.parent).setWidth 16 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_reg32 (state : MachineState) (register : Reg32) :
    state.readOperand .dword (.reg32 register) = (state.registers register.parent).setWidth 32 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_reg64 (state : MachineState) (register : Reg) :
    state.readOperand .qword (.reg64 register) = state.registers register := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_byte (state : MachineState) (address : Address) :
    state.readOperand .byte (.memory .byte address) = readLittleEndian state.memory (address.evaluate state.registers) 1 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_word (state : MachineState) (address : Address) :
    state.readOperand .word (.memory .word address) = readLittleEndian state.memory (address.evaluate state.registers) 2 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_dword (state : MachineState) (address : Address) :
    state.readOperand .dword (.memory .dword address) = readLittleEndian state.memory (address.evaluate state.registers) 4 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_qword (state : MachineState) (address : Address) :
    state.readOperand .qword (.memory .qword address) = readLittleEndian state.memory (address.evaluate state.registers) 8 := by
  simp [readOperand, readOperand64]
@[rivet] theorem MachineState.readOperand_immediate (state : MachineState) (width : Width) (value : Int) :
    state.readOperand width (.immediate value) = BitVec.ofInt width.bits value := by
  apply BitVec.eq_of_toNat_eq
  cases width <;> simp [readOperand, readOperand64, BitVec.toNat_ofInt] <;> omega

@[rivet] theorem MachineState.writeOperand_reg8 (state : MachineState) (register : Reg8) (value : BitVec 8) :
    state.writeOperand .byte (.reg8 register) value = state.writeRegister register.parent
      ((state.registers register.parent &&& ~~~(255#64 <<< register.offset)) |||
        value.setWidth 64 <<< register.offset) := by
  simp [writeOperand, writeOperand64]
@[rivet] theorem MachineState.writeOperand_reg16 (state : MachineState) (register : Reg16) (value : BitVec 16) :
    state.writeOperand .word (.reg16 register) value = state.writeRegister register.parent
      ((state.registers register.parent &&& ~~~(65535#64)) ||| value.setWidth 64) := by
  simp [writeOperand, writeOperand64]
@[rivet] theorem MachineState.writeOperand_reg32 (state : MachineState) (register : Reg32) (value : BitVec 32) :
    state.writeOperand .dword (.reg32 register) value = state.writeRegister register.parent (value.setWidth 64) := by
  simp [writeOperand, writeOperand64]
@[rivet] theorem MachineState.writeOperand_reg64 (state : MachineState) (register : Reg) (value : BitVec 64) :
    state.writeOperand .qword (.reg64 register) value = state.writeRegister register value := by
  simp [writeOperand, writeOperand64]
@[rivet] theorem MachineState.writeOperand_memory (state : MachineState) (width : Width) (address : Address)
    (value : BitVec width.bits) :
    state.writeOperand width (.memory width address) value =
      state.writeMemory (address.evaluate state.registers) width value := by
  have same : littleEndianAt (value.setWidth 64) (address.evaluate state.registers) =
      littleEndianAt value (address.evaluate state.registers) := by
    have fits : value.toNat < 2^64 := Nat.lt_of_lt_of_le value.isLt (by cases width <;> decide)
    unfold littleEndianAt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
  simp only [writeOperand, writeOperand64, MachineState.writeMemory, same]
@[rivet] theorem MachineState.writeOperand_immediate (state : MachineState) (width : Width) (operand : Int)
    (value : BitVec width.bits) :
    state.writeOperand width (.immediate operand) value = state := by
  simp [writeOperand, writeOperand64]

attribute [rivet] Reg8.parent Reg8.offset Reg16.parent Reg32.parent

attribute [rivet] Width.accumulator

attribute [rivet] Address.evaluate Scale.value Option.elim_some Option.elim_none

attribute [rivet] Width.bytes Width.bits

attribute [rivet] Condition.holds ExecutionStatus.running.injEq ExecutionStatus.exited.injEq

attribute [rivet] XmmOp.result

end Rivet.Internal
