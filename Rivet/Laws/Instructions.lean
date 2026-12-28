module
public import Rivet.Laws.Block
public import Rivet.Laws.Files
public import Rivet.Laws.Operands
public import Rivet.Laws.Regions
public import Rivet.Laws.Spelling
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Memory
import all Rivet.Laws.Block
@[expose] public section
namespace Rivet

-- `rivet_step` names the goal for each requirement after its `∃` binder.
set_option linter.unusedVariables.funArgs false

private theorem MachineState.writeOperand_flags (state : MachineState) (operand : Operand)
    (value : BitVec width.bits) :
    (state.writeOperand width operand value).carryFlag = state.carryFlag ∧
      (state.writeOperand width operand value).zeroFlag = state.zeroFlag ∧
      (state.writeOperand width operand value).signFlag = state.signFlag ∧
      (state.writeOperand width operand value).overflowFlag = state.overflowFlag := by
  unfold MachineState.writeOperand
  cases operand <;> simp [MachineState.writeRegister, MachineState.writeMemory]

private theorem ArbitraryValues.errorExceptEBADF_isError (choice : ArbitraryValues) :
    syscallError choice.errorExceptEBADF = true ∧ choice.errorExceptEBADF ≠ 0xfffffffffffffff7#64 := by
  unfold errorExceptEBADF
  split
  · decide
  · simp_all [choice.error.property]

private theorem one {initial : MachineState} (fetched : InstructionAt initial.code address length instruction)
    (location : initial.status = .running address) (choice : ArbitraryValues) :
    step initial choice = stepOp instruction (address + BitVec.ofNat 64 length) initial choice := by
  simp only [step, location, fetched]

private theorem Block.of_stepIn {R : MachineState → Prop} {E : MachineState → MachineState → Prop} {world : World}
    (transition : ∀ s choice, s.status = .running address → InstructionAt s.code address length operation →
      world.AllowsStep s (step s choice) → R s → E s (stepOp operation (address + BitVec.ofNat 64 length) s choice)) :
    Block (operation.at address length) { requires := R, changes := fun _ _ => .all, ensures := E } world :=
  fun s ⟨location, fetched⟩ pre => ⟨fun choices admitted =>
    have allowed := by simpa only [execute] using admitted 0
    ⟨_, ⟨1, by simp only [execute]⟩, Internal.MachineState.SameExcept.all (Internal.MachineState.code_step s _),
      one fetched location _ ▸ transition s (choices 0) location fetched allowed pre⟩⟩

private theorem Block.of_step {R : MachineState → Prop} {E : MachineState → MachineState → Prop}
    (transition : ∀ s choice, s.status = .running address → R s →
      E s (stepOp operation (address + BitVec.ofNat 64 length) s choice)) :
    Block (operation.at address length) { requires := R, changes := fun _ _ => .all, ensures := E } :=
  Block.of_stepIn fun s choice location _ _ => transition s choice location

theorem Contract.movd (address : BitVec 64) (destination : Xmm) (source : Reg) :
    Block (Op.at (.movd destination source) address length) {
      changes _ _ := .all
      ensures s t :=
        let value := ((s.registers source).setWidth 32).setWidth 128
        t = { s with
          xmmRegisters := fun register => if register = destination then value else s.xmmRegisters register
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  simp [stepOp, next]

theorem Contract.xmm (address : BitVec 64) (operation : XmmOp) (destination source : Xmm) :
    Block (Op.at (.xmm operation destination source) address length) {
      changes _ _ := .all
      ensures s t :=
        let value := operation.result (s.xmmRegisters destination) (s.xmmRegisters source)
        t = { s with
          xmmRegisters := fun register => if register = destination then value else s.xmmRegisters register
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  simp [stepOp, next]

theorem Contract.loadXmm (address : BitVec 64) (aligned : Bool) (destination : Xmm) (source : Address) :
    Block (Op.at (.loadXmm aligned destination source) address length) {
      requires s := ∃ (alignment : aligned = true → (source.evaluate s.registers).toNat % 16 = 0),
        permits s.kernel Access.readable (source.evaluate s.registers) 16 = true
      changes _ _ := .all
      ensures s t :=
        let pointer := source.evaluate s.registers
        let value := readLittleEndian s.memory pointer 16
        t = { s with
          xmmRegisters := fun register => if register = destination then value else s.xmmRegisters register
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ ⟨alignment, readable⟩ => ?_
  cases aligned <;> simp_all [stepOp, next]

theorem Contract.storeXmm (address : BitVec 64) (aligned : Bool) (destination : Address) (source : Xmm) :
    Block (Op.at (.storeXmm aligned destination source) address length) {
      requires s := ∃ (alignment : aligned = true → (destination.evaluate s.registers).toNat % 16 = 0),
        permits s.kernel Access.writable (destination.evaluate s.registers) 16 = true
      changes _ _ := .all
      ensures s t :=
        let pointer := destination.evaluate s.registers
        t = { s with
          memory := s.memory.storeBytes pointer 16 (littleEndianAt (s.xmmRegisters source) pointer)
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ ⟨alignment, writable⟩ => ?_
  cases aligned <;> simp_all [stepOp, next]

theorem Contract.lea (address : BitVec 64) (width : Width) (destination : Reg) (source : Address) :
    Block (Op.at (.lea width destination source) address length) {
      changes _ _ := .all
      ensures s t :=
        t = { s.writeOperand width (.register destination)
            ((source.evaluate s.registers).setWidth width.bits) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  rfl

theorem Contract.movzx (address : BitVec 64) (destination : Reg) (size : Width) (source : Operand) :
    Block (Op.at (.movzx destination size source) address length) {
      requires s := s.canRead size source = true
      changes _ _ := .all
      ensures s t :=
        t = { s.writeRegister destination ((s.readOperand size source).setWidth 64) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp only [stepOp, readable, ite_true]
  rfl

theorem Contract.movsx (address : BitVec 64) (width : Width) (destination : Reg) (size : Width)
    (source : Operand) : Block (Op.at (.movsx width destination size source) address length) {
      requires s := s.canRead size source = true
      changes _ _ := .all
      ensures s t :=
        t = { s.writeOperand width (.register destination) ((s.readOperand size source).signExtend width.bits) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp only [stepOp, readable, ite_true]
  rfl

theorem Contract.binary (address : BitVec 64) (operation : BinaryOp) (width : Width)
    (destination source : Operand) :
    Block (Op.at (.binary operation width destination source) address length) {
      requires s := s.canRead width destination = true ∧ s.canRead width source = true ∧
        (operation = .cmp ∨ operation = .test ∨ s.canWrite width destination = true)
      changes _ _ := .all
      ensures s t :=
        let left := s.readOperand width destination
        let right := s.readOperand width source
        let result := match operation with
          | .add => left + right
          | .adc => left + right + (if s.carryFlag then 1#width.bits else 0#width.bits)
          | .sub | .cmp => left - right
          | .sbb => left - right - (if s.carryFlag then 1#width.bits else 0#width.bits)
          | .and | .test => left &&& right
          | .or => left ||| right
          | .xor => left ^^^ right
        let updated := match operation with
          | .cmp | .test => s
          | _ => s.writeOperand width destination result
        t = { updated with
          status := .running (address + BitVec.ofNat 64 length)
          zeroFlag := match operation with
            | .cmp => left == right
            | _ => result == 0#width.bits
          carryFlag := match operation with
            | .add => result < left
            | .adc => result < left || (s.carryFlag && result == left)
            | .sub | .cmp => left < right
            | .sbb => left < right || (s.carryFlag && left == right)
            | .and | .or | .xor | .test => false
          overflowFlag := match operation with
            | .add => left.saddOverflow right
            | .adc => result.toInt != left.toInt + right.toInt + (if s.carryFlag then 1 else 0)
            | .sub | .cmp => left.ssubOverflow right
            | .sbb => result.toInt != left.toInt - right.toInt - (if s.carryFlag then 1 else 0)
            | .and | .or | .xor | .test => false
          signFlag := result.msb } } := by
  refine Block.of_step fun initial choice _ ⟨leftReadable, rightReadable, writable⟩ => ?_
  have permitted : (!operation.writes || initial.canWrite width destination) = true := by
    cases operation <;> simp_all [BinaryOp.writes]
  simp only [stepOp, MachineState.binary, leftReadable, rightReadable, permitted, Bool.true_and, ite_true]
  cases operation <;>
    simp [BinaryOp.writes, BinaryOp.result, BinaryOp.carry,
      BinaryOp.overflow, next, Bool.beq_eq_decide_eq, BitVec.sub_eq_iff_eq_add] <;> rfl

theorem Contract.imul (address : BitVec 64) (width : Width) (destination : Reg) (source : Operand)
    (immediate : Option Int) :
    Block (Op.at (.imul width destination source immediate) address length) {
      requires s := s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let sourceValue := s.readOperand width source
        let multiplier : BitVec width.bits := match immediate with
          | none => s.readOperand width (.register destination)
          | some value => BitVec.ofInt width.bits value
        let product := sourceValue.toInt * multiplier.toInt
        let result := sourceValue * multiplier
        ∃ sign zero : Bool,
        t = { s.writeOperand width (.register destination) result with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := result.toInt != product, overflowFlag := result.toInt != product,
          signFlag := sign, zeroFlag := zero } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  refine ⟨choice.signFlag, choice.zeroFlag, ?_⟩
  simp only [stepOp, readable, ite_true]
  simp only [next]
  cases immediate <;> rfl

theorem Contract.mul (address : BitVec 64) (signed : Bool) (source : Reg) :
    Block (Op.at (.mul signed source) address length) {
      changes _ _ := .all
      ensures s t :=
        let low := s.registers .rax * s.registers source
        let product := if signed then (s.registers .rax).signExtend 128 * (s.registers source).signExtend 128
          else (s.registers .rax).setWidth 128 * (s.registers source).setWidth 128
        let high := (product >>> 64).setWidth 64
        let wide := if signed then product != low.signExtend 128 else high != 0#64
        ∃ sign zero : Bool,
        t = { (s.writeRegister .rax low).writeRegister .rdx high with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := wide, overflowFlag := wide, signFlag := sign, zeroFlag := zero } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  refine ⟨choice.signFlag, choice.zeroFlag, ?_⟩
  simp [stepOp, next, MachineState.writeRegister]

theorem Contract.cqo (address : BitVec 64) : Block (Op.at .cqo address length) {
      changes _ _ := .all
      ensures s t :=
        t = {
          s.writeRegister .rdx ((s.registers .rax).sshiftRight 63) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  rfl

theorem Contract.div (address : BitVec 64) (width : Width) (source : Operand) :
    Block (Op.at (.div width source) address length) {
      requires s := ∃ (fits : (s.registers .rdx).setWidth width.bits < s.readOperand width source),
        s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let divisor := (s.readOperand width source).toNat
        let dividend := ((s.registers .rdx).setWidth width.bits).toNat * 2^width.bits +
          ((s.registers .rax).setWidth width.bits).toNat
        ∃ carry overflow sign zero : Bool,
        t = { (s.writeRegister .rax (BitVec.ofNat 64 (dividend / divisor))).writeRegister .rdx
            (BitVec.ofNat 64 (dividend % divisor)) with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := carry, overflowFlag := overflow, signFlag := sign, zeroFlag := zero } } := by
  refine Block.of_step fun initial choice _ ⟨fits, readable⟩ => ?_
  refine ⟨choice.carryFlag, choice.overflowFlag, choice.signFlag, choice.zeroFlag, ?_⟩
  rw [BitVec.lt_def] at fits
  simp only [stepOp, readable, fits, decide_true, Bool.and_self, ↓reduceIte, next]

theorem Contract.idiv (address : BitVec 64) (width : Width) (source : Operand) :
    Block (Op.at (.idiv width source) address length) {
      requires s := ∃ (nonzero : (s.readOperand width source).toInt ≠ 0)
          (fits : let dividend := ((s.registers .rdx).setWidth width.bits ++
            (s.registers .rax).setWidth width.bits).toInt
            let quotient := dividend.tdiv (s.readOperand width source).toInt
            (BitVec.ofInt width.bits quotient).toInt = quotient),
        s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let dividend := ((s.registers .rdx).setWidth width.bits ++
          (s.registers .rax).setWidth width.bits).toInt
        let divisor := (s.readOperand width source).toInt
        let quotient := BitVec.ofInt width.bits (dividend.tdiv divisor)
        let remainder := BitVec.ofInt width.bits (dividend.tmod divisor)
        ∃ carry overflow sign zero : Bool,
        t = { (s.writeRegister .rax (quotient.setWidth 64)).writeRegister .rdx (remainder.setWidth 64) with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := carry, overflowFlag := overflow, signFlag := sign, zeroFlag := zero } } := by
  refine Block.of_step fun initial choice _ ⟨nonzero, fits, readable⟩ => ?_
  refine ⟨choice.carryFlag, choice.overflowFlag, choice.signFlag, choice.zeroFlag, ?_⟩
  simp only [stepOp]
  rw [ite_eq_left]
  · rfl
  simp only [readable, Bool.and_eq_true, true_and, bne_iff_ne, beq_iff_eq]
  exact ⟨nonzero, fits⟩

theorem Contract.tzcnt (address : BitVec 64) (width : Width) (destination : Reg) (source : Operand) :
    Block (Op.at (.tzcnt width destination source) address length) {
      requires s := s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let value := s.readOperand width source
        let result := value.ctz
        ∃ sign overflow : Bool,
        t = { s.writeOperand width (.register destination) result with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := value == 0#width.bits, zeroFlag := result == 0#width.bits,
          signFlag := sign, overflowFlag := overflow } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  refine ⟨choice.signFlag, choice.overflowFlag, ?_⟩
  simp only [stepOp, readable, ite_true]
  simp only [next]

theorem Contract.bsr (address : BitVec 64) (width : Width) (destination : Reg) (source : Operand) :
    Block (Op.at (.bsr width destination source) address length) {
      requires s := s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let value := s.readOperand width source
        ∃ carry sign overflow : Bool,
        t = if value = 0#width.bits then
            { s with
              status := .running (address + BitVec.ofNat 64 length)
              zeroFlag := true, carryFlag := carry, signFlag := sign, overflowFlag := overflow }
          else
            { s.writeOperand width (.register destination) (BitVec.ofNat width.bits (width.bits - 1 - value.clz.toNat)) with
              status := .running (address + BitVec.ofNat 64 length)
              zeroFlag := false, carryFlag := carry, signFlag := sign, overflowFlag := overflow } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  refine ⟨choice.carryFlag, choice.signFlag, choice.overflowFlag, ?_⟩
  simp only [stepOp, readable, ite_true]
  simp only [next]
  by_cases zero : initial.readOperand width source = 0#width.bits <;> simp [zero]

theorem Contract.bt (address : BitVec 64) (width : Width) (base : Reg) (index : Operand) :
    Block (Op.at (.bt width base index) address length) {
      requires s := s.canRead width index = true
      changes _ _ := .all
      ensures s t :=
        ∃ sign overflow : Bool, t = { s with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := (s.readOperand width (.register base)).getLsbD ((s.readOperand width index).toNat % width.bits)
        signFlag := sign, overflowFlag := overflow } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  refine ⟨choice.signFlag, choice.overflowFlag, ?_⟩
  simp only [stepOp, readable, ite_true, next]

theorem Contract.cmpxchg (address : BitVec 64) (width : Width) (destination source : Operand) :
    Block (Op.at (.cmpxchg width destination source) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true ∧
        s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let accumulator := s.readOperand width (.register .rax)
        let value := s.readOperand width destination
        t = if accumulator = value then
              { s.writeOperand width destination (s.readOperand width source) with
                status := .running (address + BitVec.ofNat 64 length)
                zeroFlag := true, carryFlag := false, overflowFlag := false, signFlag := false }
            else
              { s.writeOperand width (.register .rax) value with
                status := .running (address + BitVec.ofNat 64 length)
                zeroFlag := false, carryFlag := accumulator < value, overflowFlag := accumulator.ssubOverflow value,
                signFlag := (accumulator - value).msb } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable, sourceReadable⟩ => ?_
  simp only [stepOp, readable, writable, sourceReadable, Bool.and_self, ite_true]
  simp only [next]
  by_cases equal : initial.readOperand width (.register .rax) = initial.readOperand width destination
  · simp [equal, BitVec.ssubOverflow_eq]
  · simp [equal]

theorem Contract.shift (address : BitVec 64) (operation : ShiftOp) (width : Width)
    (destination count : Operand) :
    Block (Op.at (.shift operation width destination count) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true ∧
        s.canRead .byte count = true
      changes _ _ := .all
      ensures s t :=
        let amount : Nat := (s.readOperand .byte count).toNat % if width = .qword then 64 else 32
        let value := s.readOperand width destination
        let result : BitVec width.bits := match operation with
          | .shl => value <<< amount
          | .shr => value >>> amount
          | .sar => value.sshiftRight amount
        ∃ carry overflow : Bool,
        t = { s.writeOperand width destination result with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := if amount = 0 then s.carryFlag else match operation with
            | .shl => if amount < width.bits then value.getLsbD (width.bits - amount) else carry
            | .shr => if amount < width.bits then value.getLsbD (amount - 1) else carry
            | .sar => value.getLsbD (min (amount - 1) (width.bits - 1))
          zeroFlag := if amount = 0 then s.zeroFlag else result == 0#width.bits
          signFlag := if amount = 0 then s.signFlag else result.msb
          overflowFlag := if amount = 0 then s.overflowFlag else if amount = 1 then
              (match operation with | .shl => result.msb != value.msb | .shr => value.msb | .sar => false)
            else overflow } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable, countReadable⟩ => ?_
  refine ⟨choice.carryFlag, choice.overflowFlag, ?_⟩
  simp only [stepOp, readable, writable, countReadable, Bool.and_self, ite_true, beq_iff_eq]
  generalize (initial.readOperand .byte count).toNat % (if width = .qword then 64 else 32) = amount
  by_cases zero : amount = 0 <;> cases operation <;> simp [zero, next, MachineState.writeOperand_flags]

theorem Contract.rotate (address : BitVec 64) (operation : RotateOp) (width : Width)
    (destination count : Operand) :
    Block (Op.at (.rotate operation width destination count) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true ∧
        s.canRead .byte count = true
      changes _ _ := .all
      ensures s t :=
        let amount : Nat := (s.readOperand .byte count).toNat % if width = .qword then 64 else 32
        let value := s.readOperand width destination
        let result : BitVec width.bits := match operation with
          | .rol => value.rotateLeft amount
          | .ror => value.rotateRight amount
        let carry := match operation with | .rol => result.getLsbD 0 | .ror => result.msb
        ∃ overflow : Bool,
        t = { s.writeOperand width destination result with
          status := .running (address + BitVec.ofNat 64 length)
          carryFlag := if amount = 0 then s.carryFlag else carry
          overflowFlag := if amount = 0 then s.overflowFlag else if amount = 1 then
              (match operation with | .rol => result.msb != carry | .ror => result.msb != result.getMsbD 1)
            else overflow } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable, countReadable⟩ => ?_
  refine ⟨choice.overflowFlag, ?_⟩
  simp only [stepOp, readable, writable, countReadable, Bool.and_self, ite_true, beq_iff_eq]
  generalize (initial.readOperand .byte count).toNat % (if width = .qword then 64 else 32) = amount
  by_cases zero : amount = 0 <;> cases operation <;> simp [zero, next, MachineState.writeOperand_flags]

theorem Contract.not (address : BitVec 64) (width : Width) (destination : Operand) :
    Block (Op.at (.not width destination) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true
      changes _ _ := .all
      ensures s t :=
        t = { s.writeOperand width destination (~~~s.readOperand width destination) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp only [stepOp, readable, writable, Bool.and_self, ite_true]
  rfl

theorem Contract.neg (address : BitVec 64) (width : Width) (destination : Operand) :
    Block (Op.at (.neg width destination) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true
      changes _ _ := .all
      ensures s t :=
        let value := s.readOperand width destination
        let result := 0#width.bits - value
        t = { s.writeOperand width destination result with
          status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
          carryFlag := 0#width.bits < value, overflowFlag := (0#width.bits).ssubOverflow value,
          signFlag := result.msb } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp only [stepOp, readable, writable, Bool.and_self, ite_true, next]

theorem Contract.setcc (address : BitVec 64) (condition : Condition) (destination : Operand) :
    Block (Op.at (.setcc condition destination) address length) {
      requires s := s.canWrite .byte destination = true
      changes _ _ := .all
      ensures s t :=
        t = { s.writeOperand .byte destination (if condition.holds s then 1#8 else 0#8) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ writable => ?_
  simp [stepOp, next, writable]

theorem Contract.cmovcc (address : BitVec 64) (condition : Condition) (width : Width) (destination : Reg)
    (source : Operand) :
    Block (Op.at (.cmovcc condition width destination source) address length) {
      requires s := s.canRead width source = true
      changes _ _ := .all
      ensures s t :=
        let value := if condition.holds s then s.readOperand width source
          else s.readOperand width (.register destination)
        t = { s.writeOperand width (.register destination) value with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp only [stepOp, readable, ite_true]
  rfl

theorem Contract.inc (address : BitVec 64) (width : Width) (destination : Operand) :
    Block (Op.at (.inc width destination) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true
      changes _ _ := .all
      ensures s t :=
        let value := s.readOperand width destination
        let result := value + 1#width.bits
        t = { s.writeOperand width destination result with
          status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
          signFlag := result.msb, overflowFlag := value.saddOverflow 1#width.bits } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp only [stepOp, readable, writable, Bool.and_self, ite_true, next]

theorem Contract.dec (address : BitVec 64) (width : Width) (destination : Operand) :
    Block (Op.at (.dec width destination) address length) {
      requires s := s.canRead width destination = true ∧ s.canWrite width destination = true
      changes _ _ := .all
      ensures s t :=
        let value := s.readOperand width destination
        let result := value - 1#width.bits
        t = { s.writeOperand width destination result with
          status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
          signFlag := result.msb, overflowFlag := value.ssubOverflow 1#width.bits } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp only [stepOp, readable, writable, Bool.and_self, ite_true, next]

theorem Contract.nop (address : BitVec 64) : Block (Op.at .nop address length) {
      changes _ _ := .all
      ensures s t :=
        t = { s with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  simp [stepOp, next]

theorem Contract.jmp (address : BitVec 64) (target : Operand) :
    Block (Op.at (.jmp target) address length) {
      requires s := s.canRead .qword target = true
      changes _ _ := .all
      ensures s t := t = { s with status := .running (s.readOperand .qword target) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp [stepOp, readable]

theorem Contract.jcc (address : BitVec 64) (condition : Condition) (target : BitVec 64) :
    Block (Op.at (.jcc condition target) address length) {
      changes _ _ := .all
      ensures s t :=
        t = if condition.holds s then { s with status := .running target }
          else { s with status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ _ => ?_
  rfl

theorem Contract.push (address : BitVec 64) (source : Operand) :
    Block (Op.at (.push source) address length) {
      requires s := s.canRead .qword source = true ∧
        permits s.kernel Access.writable (s.registers .rsp - 8#64) 8 = true
      changes _ _ := .all
      ensures s t :=
        t = {
          (s.writeMemory (s.registers .rsp - 8#64) .qword (s.readOperand .qword source)).writeRegister
            .rsp (s.registers .rsp - 8#64) with status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp only [stepOp, readable, writable, Bool.and_self, ite_true]
  simp [next, MachineState.writeRegister, MachineState.writeMemory]

theorem Contract.pop (address : BitVec 64) (destination : Reg) : Block (Op.at (.pop destination) address length) {
      requires s := permits s.kernel Access.readable (s.registers .rsp) 8 = true
      changes _ _ := .all
      ensures s t :=
        t = {
          (s.writeRegister .rsp (s.registers .rsp + 8#64)).writeRegister destination
            (readLittleEndian s.memory (s.registers .rsp) 8) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp [stepOp, readable, next, MachineState.writeRegister]

theorem Contract.call (address : BitVec 64) (target : Operand) :
    Block (Op.at (.call target) address length) {
      requires s := s.canRead .qword target = true ∧
        permits s.kernel Access.writable (s.registers .rsp - 8#64) 8 = true
      changes _ _ := .all
      ensures s t :=
        t = {
          (s.writeMemory (s.registers .rsp - 8#64) .qword
            (address + BitVec.ofNat 64 length)).writeRegister .rsp (s.registers .rsp - 8#64) with
          status := .running (s.readOperand .qword target) } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp [stepOp, readable, writable]

theorem Contract.ret (address : BitVec 64) : Block (Op.at .ret address length) {
      requires s := permits s.kernel Access.readable (s.registers .rsp) 8 = true
      changes _ _ := .all
      ensures s t :=
        t = { s.writeRegister .rsp (s.registers .rsp + 8#64) with
          status := .running (readLittleEndian s.memory (s.registers .rsp) 8) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp_all [MachineState.writeRegister, stepOp]

theorem Contract.leave (address : BitVec 64) : Block (Op.at .leave address length) {
      requires s := permits s.kernel Access.readable (s.registers .rbp) 8 = true
      changes _ _ := .all
      ensures s t :=
        t = {
          (s.writeRegister .rsp (s.registers .rbp + 8#64)).writeRegister .rbp
            (readLittleEndian s.memory (s.registers .rbp) 8) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ readable => ?_
  simp [stepOp, readable, next, MachineState.writeRegister]

private theorem permits_element {width : Width} (allowed : permits kernel test base
      ((if repeated then count.toNat else 1) * width.bytes) = true)
    (left : ¬(repeated = true ∧ count = 0#64)) : permits kernel test base width.bytes = true := by
  rw [Internal.permits_iff] at *
  suffices width.bytes ≤ (if repeated then count.toNat else 1) * width.bytes from
    ⟨by omega, fun address low high => allowed.2 address low (by omega)⟩
  have : 0 < count.toNat ∨ repeated = false := by
    cases repeated <;> simp_all [← BitVec.toNat_inj]
    omega
  split <;> rcases this with _ | _ <;> simp_all
  exact Nat.le_mul_of_pos_left _ ‹_›

-- With REP, the contract requires permission for the remaining range. Each step stores at most one element.
theorem Contract.stos (address : BitVec 64) (width : Width) (repeated : Bool) :
    Block (Op.at (.stos width repeated) address length) {
      requires s := permits s.kernel Access.writable (s.registers .rdi)
          ((if repeated then (s.registers .rcx).toNat else 1) * width.bytes) = true
      changes _ _ := .all
      ensures s t :=
        let count := s.registers .rcx
        let pointer := s.registers .rdi
        let stored := (s.writeMemory pointer width (s.registers .rax)).writeRegister .rdi
          (pointer + BitVec.ofNat 64 width.bytes)
        t = if repeated = true ∧ count = 0#64 then { s with status := .running (address + BitVec.ofNat 64 length) }
            else if repeated then { stored.writeRegister .rcx (count - 1#64) with
              status := .running (if count = 1#64 then address + BitVec.ofNat 64 length else address) }
            else { stored with status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice location writable => ?_
  intro count pointer stored
  by_cases empty : repeated = true ∧ count = 0#64
  · simp [stepOp, empty, count, next]
  · have element := permits_element writable empty
    simp only [stepOp, Bool.and_eq_true, beq_iff_eq, empty, ↓reduceIte, element, stored, pointer, count, next]
    cases repeated
    · rfl
    · have left : initial.registers .rcx ≠ 0#64 := fun zero => empty ⟨rfl, zero⟩
      by_cases one : initial.registers .rcx = 1#64 <;> simp [one, left, location, MachineState.writeRegister, MachineState.writeMemory]

theorem Contract.movs (address : BitVec 64) (width : Width) (repeated : Bool) :
    Block (Op.at (.movs width repeated) address length) {
      requires s := permits s.kernel Access.readable (s.registers .rsi)
          ((if repeated then (s.registers .rcx).toNat else 1) * width.bytes) = true ∧
        permits s.kernel Access.writable (s.registers .rdi)
          ((if repeated then (s.registers .rcx).toNat else 1) * width.bytes) = true
      changes _ _ := .all
      ensures s t :=
        let count := s.registers .rcx
        let pointer := s.registers .rdi
        let source := s.registers .rsi
        let stored := ((s.writeMemory pointer width (readLittleEndian s.memory source width.bytes)).writeRegister .rsi
          (source + BitVec.ofNat 64 width.bytes)).writeRegister .rdi (pointer + BitVec.ofNat 64 width.bytes)
        t = if repeated = true ∧ count = 0#64 then { s with status := .running (address + BitVec.ofNat 64 length) }
            else if repeated then { stored.writeRegister .rcx (count - 1#64) with
              status := .running (if count = 1#64 then address + BitVec.ofNat 64 length else address) }
            else { stored with status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice location ⟨readable, writable⟩ => ?_
  intro count pointer source stored
  by_cases empty : repeated = true ∧ count = 0#64
  · simp [stepOp, empty, count, next]
  · have element := permits_element writable empty
    simp only [stepOp, Bool.and_eq_true, beq_iff_eq, empty, ↓reduceIte, permits_element readable empty, element,
      Bool.and_self, stored, source, pointer, count, next]
    cases repeated
    · rfl
    · have left : initial.registers .rcx ≠ 0#64 := fun zero => empty ⟨rfl, zero⟩
      by_cases one : initial.registers .rcx = 1#64 <;> simp [one, left, location, MachineState.writeRegister, MachineState.writeMemory]

theorem Contract.sysExitGroup (address : BitVec 64) : Block (Op.at .syscall address length) {
      requires s := s.registers .rax = 231#64
      changes _ _ := .all
      ensures s t :=
        t = { s with
          status := .exited ((s.registers .rdi).setWidth 8) } } := by
  refine Block.of_step fun initial choice _ number => ?_
  simp [stepOp, number]

abbrev World.returning (world : World) (post : MachineState → MachineState → Prop)
    (s t : MachineState) : Prop :=
  world.allows s.files s.syscall (t.registers .rax) ∧ post s t

private theorem Block.of_syscall {world : World} {R : MachineState → Prop} {E : MachineState → MachineState → Prop}
    (transition : ∀ s choice, s.status = .running address → R s →
      E s (stepOp .syscall (address + BitVec.ofNat 64 length) s choice))
    (returned : ∀ s t, E s t → t.status = .running (address + BitVec.ofNat 64 length) := by
      intro s t h
      repeat' first | (subst t; rfl) | refine Or.elim h (fun h => ?_) (fun h => ?_) | obtain ⟨_, h⟩ := h) :
    Block (Op.at .syscall address length) {
      requires := R
      changes _ _ := .all
      ensures := world.returning E } world := by
  refine Block.of_stepIn fun s choice location fetched allowed pre => ?_
  have result := transition s choice location pre
  rw [one fetched location choice] at allowed
  exact ⟨allowed address length location fetched _ (returned _ _ result), result⟩

theorem Contract.sysWrite (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 1#64)
          (named : (s.registers .rdi).setWidth 32 = descriptor)
          (ready : s.files.writeReady descriptor (s.registers .rdx).toNat = true),
        permits s.kernel Access.readable (s.registers .rsi) (s.registers .rdx).toNat = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let buffer := s.registers .rsi
        let count := s.registers .rdx
        (∃ rcx r11 returned,
          (s.files.writable descriptor = true ∧ returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧
            (count = 0#64 ∨ returned ≠ 0#64) ∧ (s.files.isPipe descriptor = true → returned = count)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := s.files.put descriptor (readSlice s.memory buffer returned.toNat)
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            (s.files.writable descriptor = false → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, named, ready, readable⟩ => ?_
  simp only [stepOp, number, named, ready, Bool.not_true, readable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases access : initial.files.writable descriptor = true
  case neg =>
    exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64,
      by simp [syscallError, access], by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simp only [writeCount, Bool.and_eq_true, decide_eq_true_eq] at ok
    simpa [access, and_assoc, BitVec.le_def, ← BitVec.toNat_inj] using ok
  · exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp⟩, rfl⟩

theorem Contract.sysRead (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 0#64)
          (named : (s.registers .rdi).setWidth 32 = descriptor)
          (ready : s.files.readReady descriptor (s.registers .rdx).toNat = true),
        permits s.kernel Access.writable (s.registers .rsi) (s.registers .rdx).toNat = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let buffer := s.registers .rsi
        let count := s.registers .rdx
        let unread := s.files.unread descriptor
        (∃ rcx r11 returned,
          (s.files.readable descriptor = true ∧ returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
            (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes buffer count.toNat
              (bytesAt (unread.take returned.toNat) buffer s.memory)
            files := s.files.consume descriptor returned.toNat
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            (s.files.readable descriptor = false → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, named, ready, writable⟩ => ?_
  simp only [stepOp, number, named, ready, Bool.not_true, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases access : initial.files.readable descriptor = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have arrayBytes (l : List (Fin 256)) :
      Internal.arrayAt l.toArray (initial.registers .rsi) initial.memory =
        bytesAt l (initial.registers .rsi) initial.memory := by
    funext address; simp [Internal.arrayAt, bytesAt]
  simp only [arrayBytes]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simpa [access, readCount, and_assoc, or_assoc, BitVec.le_def, ← BitVec.toNat_inj] using ok
  · exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp⟩, rfl⟩

private theorem freshMapping {kernel : Kernel} {base : BitVec 64} {size : Nat} (positive : 0 < size)
    (low : 4096 ≤ base.toNat) (aligned : base.toNat % 4096 = 0) (below : base.toNat + size ≤ 0x7ffffffff000)
    (free : permits kernel (· == .unmapped) base size = true) : ∃ region, kernel.FreshMapping region base size := by
  obtain ⟨fits, unmapped⟩ := Internal.permits_iff.mp free
  exact ⟨Internal.Region.root base size fits, positive, low, aligned, below,
    Internal.Region.root_has .., Internal.Region.root_length .., fun other inside => by
    simpa [Internal.Region.root_base, Internal.Region.root_length] using unmapped other inside.1 inside.2⟩

theorem Contract.sysMmap (address : BitVec 64) (access : Access) (size : Nat) (fixed : Bool) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 9#64)
          (flags : (if s.registers .r10 == 0x22#64 then some false
            else if s.registers .r10 == 0x32#64 then some true else none) = some fixed)
          (protection : Access.ofProtection (s.registers .rdx) = some access)
          (sized : ((s.registers .rsi).toNat + 4095) / 4096 * 4096 = size),
        permits s.kernel (fun access => !access.executable) (s.registers .rdi)
          (if fixed then size else 0) = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        (∃ rcx r11 returned,
          ((if fixed then returned = s.registers .rdi ∧ 0 < size ∧ 4096 ≤ returned.toNat ∧
              returned.toNat % 4096 = 0 ∧ returned.toNat + size ≤ 0x7ffffffff000
            else ∃ region, s.kernel.FreshMapping region returned size) ∧ (s.registers .r9 &&& 4095#64) = 0#64) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes returned size (fun _ => 0)
            kernel := s.kernel.setAccess returned size access
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned lost, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            kernel := if fixed && lost then s.kernel.setAccess (s.registers .rdi) size .unmapped else s.kernel
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, flags, protection, sized, plain⟩ => ?_
  have r10 : (initial.registers .r10 == 0x32#64) = fixed ∧ (initial.registers .r10 == 0x22#64 || fixed) = true := by
    revert flags
    split <;> simp_all <;> split <;> simp_all
  have kept : (fixed && mmapFits size (initial.registers .r9) (initial.registers .rdi) &&
      !permits initial.kernel (fun access => !access.executable) (initial.registers .rdi) size) = false := by
    cases fixed <;> simp_all
  simp only [stepOp, number, r10, protection, sized, kept, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases placed : (mmapFits size (initial.registers .r9) choice.returned &&
      if fixed then choice.returned == initial.registers .rdi
      else permits initial.kernel (· == .unmapped) choice.returned size) = true
  · simp only [placed, ↓reduceIte]
    simp only [mmapFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at placed
    obtain ⟨⟨⟨⟨⟨positive, offsetAligned⟩, low⟩, aligned⟩, below⟩, landed⟩ := placed
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ⟨?_, offsetAligned⟩, rfl⟩
    cases fixed
    · exact freshMapping positive low aligned below (by simpa using landed)
    · exact ⟨by simpa using landed, positive, low, aligned, below⟩
  · exact .inr ⟨choice.rcx, choice.r11, _, _, choice.error.property, by simp only [placed]; rfl⟩

theorem Contract.sysMprotect (address : BitVec 64) (access : Access) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 10#64)
          (protection : Access.ofProtection (s.registers .rdx) = some access)
          (sized : ((s.registers .rsi).toNat + 4095) / 4096 * 4096 = 4096),
        permits s.kernel (fun access => access.mapped && !access.executable)
          (s.registers .rdi) 4096 = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let base := s.registers .rdi
        (∃ rcx r11,
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            kernel := s.kernel.setAccess base 4096 access
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, protection, sized, plain⟩ => ?_
  simp only [stepOp, number, protection, sized, plain, next, BitVec.reduceBEq, Nat.reduceBEq,
    Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  split
  · exact .inr ⟨_, _, _, choice.error.property, rfl⟩
  split
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, _, choice.error.property, rfl⟩

theorem Contract.sysMunmap (address : BitVec 64) (size : Nat) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 11#64)
          (sized : ((s.registers .rsi).toNat + 4095) / 4096 * 4096 = size),
        permits s.kernel (fun access => !access.executable) (s.registers .rdi) size = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let base := s.registers .rdi
        (∃ rcx r11,
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            kernel := s.kernel.setAccess base size .unmapped
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, sized, plain⟩ => ?_
  simp only [stepOp, number, sized, plain, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inr ⟨_, _, _, choice.error.property, rfl⟩
  split
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, _, choice.error.property, rfl⟩

theorem Contract.sysMremap (address : BitVec 64) (oldSize size : Nat) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 25#64) (flags : s.registers .r10 = 1#64)
          (oldSized : ((s.registers .rsi).toNat + 4095) / 4096 * 4096 = oldSize)
          (sized : ((s.registers .rdx).toNat + 4095) / 4096 * 4096 = size)
          (aligned : (s.registers .rdi).toNat % 4096 = 0) (positive : 0 < oldSize) (grows : oldSize < size),
        permits s.kernel (· == .readWrite) (s.registers .rdi) oldSize = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let base := s.registers .rdi
        let tail := base + BitVec.ofNat 64 oldSize
        (∃ rcx r11, (∃ whole region : Region, whole.Has base size ∧ whole.length = size ∧
            s.kernel.FreshMapping region tail (size - oldSize)) ∧
          t = { ((s.writeRegister .rax base).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes tail (size - oldSize) (fun _ => 0)
            kernel := s.kernel.setAccess tail (size - oldSize) .readWrite
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (∃ region, s.kernel.FreshMapping region returned size) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes returned size
              (bytesAt (readSlice s.memory base oldSize) returned (fun _ => 0))
            kernel := (s.kernel.setAccess returned size .readWrite).setAccess base oldSize .unmapped
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, flags, oldSized, sized, aligned, positive, grows, owned⟩ => ?_
  simp only [stepOp, number, flags, oldSized, sized, aligned, positive, grows, owned, next, BitVec.reduceBEq,
    Bool.false_eq_true, Bool.and_self, decide_true, beq_self_eq_true, ↓reduceIte]
  split
  · next stays =>
    simp only [mmapFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stays
    obtain ⟨⟨_, ⟨⟨_, low⟩, _⟩, below⟩, free⟩ := stays
    have tail : (initial.registers .rdi + BitVec.ofNat 64 oldSize).toNat = (initial.registers .rdi).toNat + oldSize := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨region, fresh⟩ := freshMapping (by omega) (by omega) (by omega) (by omega) free
    exact .inl ⟨_, _, ⟨Internal.Region.root _ size (by omega), region, Internal.Region.root_has ..,
      Internal.Region.root_length .., fresh⟩, rfl⟩
  split
  · next moves =>
    simp only [mmapFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at moves
    obtain ⟨⟨⟨⟨_, low⟩, placed⟩, below⟩, free⟩ := moves
    refine .inr (.inl ⟨choice.rcx, choice.r11, choice.returned, freshMapping (by omega) low placed below free, ?_⟩)
    have copied : Internal.arrayAt (readSlice initial.memory (initial.registers .rdi) oldSize).toArray choice.returned
        (fun _ => 0) = bytesAt (readSlice initial.memory (initial.registers .rdi) oldSize) choice.returned (fun _ => 0) := by
      funext address; simp [Internal.arrayAt, bytesAt]
    rw [copied]
  · exact .inr (.inr ⟨_, _, _, choice.error.property, rfl⟩)

theorem Contract.sysBrk (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := s.registers .rax = 12#64
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let target := s.registers .rdi
        let current := s.kernel.programBreak
        let oldPage := (current.toNat + 4095) / 4096 * 4096
        let newPage := (target.toNat + 4095) / 4096 * 4096
        (∃ rcx r11 base size access,
          (s.kernel.breakStart ≤ target ∧ newPage ≤ 0x7ffffffff000 ∧
            ((oldPage ≤ newPage ∧ base = BitVec.ofNat 64 oldPage ∧ size = newPage - oldPage ∧ access = .readWrite ∧
                ∃ region : Region, region.Has base size ∧ region.length = size ∧ s.kernel.Unmapped region) ∨
              (newPage < oldPage ∧ oldPage ≤ 0x7ffffffff000 ∧ base = BitVec.ofNat 64 newPage ∧ size = oldPage - newPage ∧
                access = .unmapped))) ∧
          t = { ((s.writeRegister .rax target).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes base size (fun _ => 0)
            kernel := (s.kernel.setBreak target).setAccess base size access
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11,
          t = { ((s.writeRegister .rax current).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ number => ?_
  simp only [stepOp, number, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases grows : (initial.kernel.programBreak.toNat + 4095) / 4096 * 4096 ≤
      ((initial.registers .rdi).toNat + 4095) / 4096 * 4096 <;>
    simp only [grows, Nat.min_def, Nat.max_def, ↓reduceIte] <;> split <;>
    try exact .inr ⟨choice.rcx, choice.r11, rfl⟩
  all_goals
    rename_i moves
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at moves
    obtain ⟨⟨⟨low, below⟩, returned⟩, moves⟩ := moves
    refine .inl ⟨choice.rcx, choice.r11, ?_⟩
  · obtain ⟨fit, free⟩ := Internal.permits_iff.mp moves
    refine ⟨_, _, .readWrite, ⟨low, below, .inl ⟨trivial, rfl, rfl, rfl, Internal.Region.root _ _ fit,
      Internal.Region.root_has .., Internal.Region.root_length .., fun other inside => ?_⟩⟩, rfl⟩
    simpa [Internal.Region.root_base, Internal.Region.root_length] using free other inside.1 inside.2
  · exact ⟨_, _, .unmapped, ⟨low, below, .inr ⟨by omega, moves.1, rfl, rfl, rfl⟩⟩, rfl⟩

theorem Contract.sysArchPrctl (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 158#64)
          (code : s.registers .rdi = 0x1002#64)
          (user : s.registers .rsi < 0x7ffffffff000#64), True
      changes _ _ := .all
      ensures := world.returning fun s t =>
        ∃ rcx r11,
          t = { (((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11).writeRegister .fsBase
              (s.registers .rsi) with
            status := .running (address + BitVec.ofNat 64 length) } } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, code, user, _⟩ => ?_
  exact ⟨choice.rcx, choice.r11, by simp [stepOp, number, code, user, next, MachineState.writeRegister]⟩

theorem Contract.sysSetTidAddress (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := s.registers .rax = 218#64
      changes _ _ := .all
      ensures := world.returning fun s t =>
        ∃ rcx r11,
          t = { ((s.writeRegister .rax s.kernel.tid).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) } } world := by
  refine Block.of_syscall fun initial choice _ number => ?_
  exact ⟨choice.rcx, choice.r11, by simp [stepOp, number, next]⟩

theorem Contract.sysIoctl (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 16#64)
          (request : (s.registers .rsi).setWidth 32 = 0x5413#32),
        permits s.kernel Access.writable (s.registers .rdx) 8 = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let buffer := s.registers .rdx
        (∃ rcx r11 bytes, (s.files.descriptors ((s.registers .rdi).setWidth 32)).isSome = true ∧
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes buffer 8 bytes
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            ((s.files.descriptors ((s.registers .rdi).setWidth 32)).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, request, writable⟩ => ?_
  simp only [stepOp, number, request, writable, next, BitVec.reduceBEq, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  by_cases access : (initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, choice.bytes, trivial, by simp [zero]⟩
  exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp⟩, by simp [zero]⟩

theorem Contract.sysWritev (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 20#64)
          (file : (s.registers .rdi).setWidth 32 = descriptor)
          (count : (s.registers .rdx).toNat ≤ 1024)
          (ready : s.files.writeReady descriptor
            ((iovecs s.memory (s.registers .rsi) (s.registers .rdx).toNat).map Prod.snd).sum = true),
        permits s.kernel Access.readable (s.registers .rsi)
          (16 * (s.registers .rdx).toNat) = true ∧
        ((iovecs s.memory (s.registers .rsi) (s.registers .rdx).toNat).all fun slice =>
          permits s.kernel Access.readable slice.1 slice.2) = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let slices := iovecs s.memory (s.registers .rsi) (s.registers .rdx).toNat
        let total := (slices.map Prod.snd).sum
        (∃ rcx r11 returned,
          (s.files.writable descriptor = true ∧ returned.toNat ≤ total ∧ returned ≤ 0x7ffff000#64 ∧
            (total = 0 ∨ returned ≠ 0#64) ∧ (s.files.isPipe descriptor = true → returned.toNat = total)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := s.files.put descriptor (readSlices s.memory slices returned.toNat)
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            ((s.files.descriptors descriptor).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, file, count, ready, table, buffers⟩ => ?_
  simp only [stepOp, number, file, ready, Bool.not_true, count, decide_true, table, buffers, next, BitVec.reduceBEq,
    Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  by_cases access : (initial.files.descriptors descriptor).isSome = true
  case neg =>
    exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64,
      by simp [syscallError, access], by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simp only [writeCount, Bool.and_eq_true, decide_eq_true_eq] at ok
    simpa [and_assoc] using ok
  · exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp⟩, rfl⟩

theorem Contract.mov (address : BitVec 64) (width : Width) (destination source : Operand) :
    Block (Op.at (.mov width destination source) address length) {
      requires s := s.canRead width source = true ∧
        s.canWrite width destination = true
      changes _ _ := .all
      ensures s t :=
        t = { s.writeOperand width destination (s.readOperand width source) with
          status := .running (address + BitVec.ofNat 64 length) } } := by
  refine Block.of_step fun initial choice _ ⟨readable, writable⟩ => ?_
  simp only [stepOp, readable, writable, Bool.and_self, ite_true]
  rfl

theorem Contract.sysReadv (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 19#64)
          (file : (s.registers .rdi).setWidth 32 = descriptor)
          (count : (s.registers .rdx).toNat ≤ 1024)
          (ready : s.files.readReady descriptor
            ((iovecs s.memory (s.registers .rsi) (s.registers .rdx).toNat).map Prod.snd).sum = true),
        permits s.kernel Access.readable (s.registers .rsi)
          (16 * (s.registers .rdx).toNat) = true ∧
        ((iovecs s.memory (s.registers .rsi) (s.registers .rdx).toNat).all fun slice =>
          permits s.kernel Access.writable slice.1 slice.2) = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let slices := iovecs s.memory (s.registers .rsi) (s.registers .rdx).toNat
        let total := (slices.map Prod.snd).sum
        let unread := s.files.unread descriptor
        (∃ rcx r11 returned,
          (s.files.readable descriptor = true ∧ returned.toNat ≤ total ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
            (total = 0 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := storeSlices s.memory (unread.take returned.toNat) slices
            files := s.files.consume descriptor returned.toNat
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            ((s.files.descriptors descriptor).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, file, count, ready, table, buffers⟩ => ?_
  simp only [stepOp, number, file, ready, Bool.not_true, count, decide_true, table, buffers, next, BitVec.reduceBEq,
    Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  by_cases access : (initial.files.descriptors descriptor).isSome = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simpa [readCount, and_assoc, or_assoc] using ok
  · exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp⟩, rfl⟩

theorem Contract.sysLseek (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 8#64)
          (file : (s.registers .rdi).setWidth 32 = descriptor)
          (whence : (s.registers .rdx).setWidth 32 ≤ 2#32), True
      changes _ _ := .all
      ensures := world.returning fun s t =>
        (∃ rcx r11 position,
          s.files.seeks descriptor (s.registers .rsi).toInt ((s.registers .rdx).setWidth 32) position = true ∧
          t = { ((s.writeRegister .rax (BitVec.ofNat 64 position)).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := if s.files.isRegular descriptor then s.files.setPosition descriptor position else s.files
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            ((s.files.descriptors descriptor).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, file, whence, _⟩ => ?_
  simp only [stepOp, number, file, whence, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases access : (initial.files.descriptors descriptor).isSome = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  next sought => exact .inl ⟨choice.rcx, choice.r11, choice.returned.toNat, sought, by simp⟩
  exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp⟩, by simp⟩

theorem Contract.sysSchedGetaffinity (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 204#64)
          (thread : s.registers .rdi = 0#64),
        permits s.kernel Access.writable (s.registers .rdx) (s.registers .rsi).toNat = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let mask := s.registers .rdx
        let size := (s.registers .rsi).toNat
        (∃ (rcx r11 : BitVec 64) (written : List (Fin 256)), (written.length ≤ size ∧ ∃ byte ∈ written, byte ≠ 0) ∧
          t = { ((s.writeRegister .rax (BitVec.ofNat 64 written.length)).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes mask size (bytesAt written mask s.memory)
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, thread, writable⟩ => ?_
  simp only [stepOp, number, thread, writable, next, BitVec.reduceBEq, Bool.false_eq_true, Bool.and_self,
    ↓reduceIte]
  by_cases success : (choice.returned.toNat ≤ (initial.registers .rsi).toNat &&
      ((readSlice choice.bytes (initial.registers .rdx) (initial.registers .rsi).toNat).take
        choice.returned.toNat).any (· != 0)) = true
  · have written := success
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at written
    refine .inl ⟨choice.rcx, choice.r11,
      (readSlice choice.bytes (initial.registers .rdx) (initial.registers .rsi).toNat).take choice.returned.toNat,
      ⟨by simp [readSlice, written.1], written.2⟩, ?_⟩
    simp only [success, ↓reduceIte]
    simp [readSlice, written.1]
  simp only [success, Bool.false_eq_true, ↓reduceIte]
  exact .inr ⟨choice.rcx, choice.r11, _, choice.error.property, by simp⟩

theorem Contract.sysClose (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 3#64),
        (s.registers .rdi).setWidth 32 = descriptor
      changes _ _ := .all
      ensures := world.returning fun s t =>
        (∃ rcx r11, (s.files.descriptors descriptor).isSome = true ∧
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := s.files.close descriptor
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            (returned = 0xfffffffffffffff7#64 ↔ s.files.descriptors descriptor = none)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := s.files.close descriptor
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, named⟩ => ?_
  simp only [stepOp, number, named, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  cases h : initial.files.descriptors descriptor with
  | none => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by decide, rfl⟩
  | some d =>
    by_cases zero : choice.returned = 0#64
    · exact .inl ⟨choice.rcx, choice.r11, rfl, by simp [zero]⟩
    exact .inr ⟨choice.rcx, choice.r11, choice.errorExceptEBADF, by simp [choice.errorExceptEBADF_isError], by simp [zero]⟩

theorem Contract.sysOpen (address : BitVec 64) (path : Path) (flags : BitVec 32)
    (supported : flags = 0#32 ∨ flags = 0x8000#32 ∨ openForOutput flags = true) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 2#64)
          (named : readPath s.memory (s.registers .rdi) = path)
          (mode : (s.registers .rsi).setWidth 32 = flags),
        permits s.kernel Access.readable (s.registers .rdi) (min (path.length + 1) 4096) = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        (∃ rcx r11 returned id,
          (s.files.openId path (openForOutput flags) = some id ∧
            path ≠ [] ∧ path.length < 4096 ∧
            returned < 0x80000000#64 ∧
            s.files.descriptors (returned.setWidth 32) = none ∧
            ∀ i < (returned.setWidth 32).toNat, s.files.descriptors (BitVec.ofNat 32 i) ≠ none) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := if openForOutput flags then
              s.files.openOutput (returned.setWidth 32) path ((flags &&& appendFlag) != 0#32)
              else s.files.openFile (returned.setWidth 32) path
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, named, mode, readable⟩ => ?_
  simp only [stepOp, number, named, mode, supported, readable, next, BitVec.reduceBEq, Bool.false_eq_true,
    and_self, ↓reduceIte]
  split
  case' h_2 id found =>
    split
    next ok => exact .inl ⟨choice.rcx, choice.r11, choice.returned, id, ⟨found, ok⟩, rfl⟩
  all_goals exact .inr ⟨choice.rcx, choice.r11, _, choice.error.property, rfl⟩

theorem Contract.sysPipe (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 22#64),
        permits s.kernel Access.writable (s.registers .rdi) 8 = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let buffer := s.registers .rdi
        (∃ (rcx r11 : BitVec 64) (reader writer : BitVec 32),
          (reader < 0x80000000#32 ∧ writer < 0x80000000#32 ∧ reader ≠ writer ∧
            s.files.descriptors reader = none ∧ s.files.descriptors writer = none) ∧
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes buffer 8 (littleEndianAt (writer ++ reader) buffer)
            files := s.files.newPipe reader writer
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, syscallError returned = true ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, writable⟩ => ?_
  simp only [stepOp, number, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, _, _, ?_, rfl⟩
    simp [and_assoc] at ok
    exact ok.2
  · exact .inr ⟨choice.rcx, choice.r11, _, choice.error.property, rfl⟩

theorem Contract.sysFstat (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 5#64)
          (file : (s.registers .rdi).setWidth 32 = descriptor),
        permits s.kernel Access.writable (s.registers .rsi) 144 = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let buffer := s.registers .rsi
        (∃ rcx r11 bytes, s.files.matchesStat descriptor buffer bytes = true ∧
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes buffer 144 bytes
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            (returned = 0xfffffffffffffff7#64 ↔ s.files.descriptors descriptor = none)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, file, writable⟩ => ?_
  simp only [stepOp, number, file, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next closed => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [closed] <;> decide, rfl⟩
  rename_i present
  simp only [present, iff_false]
  split
  · next ok => exact .inl ⟨choice.rcx, choice.r11, choice.bytes, (Bool.and_eq_true _ _ |>.mp ok).2, rfl⟩
  · exact .inr ⟨choice.rcx, choice.r11, _, choice.errorExceptEBADF_isError, rfl⟩

theorem Contract.sysFcntl (address : BitVec 64) (descriptor command : BitVec 32)
    (supported : command = 1#32 ∨ command = 3#32 ∨ command = 1031#32 ∨ command = 1032#32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 72#64)
          (file : (s.registers .rdi).setWidth 32 = descriptor),
        (s.registers .rsi).setWidth 32 = command
      changes _ _ := .all
      ensures := world.returning fun s t =>
        (∃ rcx r11 result,
          s.files.matchesFcntl descriptor command ((s.registers .rdx).setWidth 32) result = true ∧
          t = { ((s.writeRegister .rax result).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            (s.files.descriptors descriptor = none → returned = 0xfffffffffffffff7#64) ∧
            (returned = 0xfffffffffffffff7#64 → s.files.descriptors descriptor = none ∨
              command = 1031#32 ∨ command = 1032#32)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, file, operation⟩ => ?_
  simp only [stepOp, number, file, operation, supported, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next closed => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [closed] <;> decide, rfl⟩
  rename_i present
  simp only [present, false_implies, true_and, false_or]
  split
  · next ok => exact .inl ⟨choice.rcx, choice.r11, choice.returned, ok, rfl⟩
  · refine .inr ⟨choice.rcx, choice.r11, _, ?_, rfl⟩
    split
    · exact ⟨choice.error.property, fun _ => ‹_›⟩
    · simp [choice.errorExceptEBADF_isError]

theorem Contract.sysSplice (address : BitVec 64) (source target : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 275#64)
          (input : (s.registers .rdi).setWidth 32 = source)
          (output : (s.registers .rdx).setWidth 32 = target)
          (mode : s.registers .rsi = 0#64 ∧ s.registers .r10 = 0#64 ∧
            (s.registers .r9).setWidth 32 = 0#32)
          (pipe : ((s.registers .r8).toNat == 0 || s.files.isPipe source || s.files.isPipe target) = true)
          (readable : s.files.readReady source (s.registers .r8).toNat = true)
          (writable : s.files.writeReady target (s.registers .r8).toNat (splice := true) = true), True
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let count := s.registers .r8
        let unread := s.files.unread source
        (∃ rcx r11 returned,
          ((count = 0#64 ∨ s.files.readable source = true ∧ s.files.writable target = true ∧
            s.files.appending target = false) ∧
            returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
            (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := (s.files.consume source returned.toNat).put target (unread.take returned.toNat)
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
          (count ≠ 0#64 → s.files.readable source = true → s.files.writable target = true →
            s.files.appending target = true → returned = -22#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, input, output, mode, pipe, readable, writable, _⟩ => ?_
  simp only [stepOp, number, input, output, mode, pipe, readable, writable, true_and, next,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inr ⟨choice.rcx, choice.r11, -22#64, ⟨by decide, by intros; rfl⟩, rfl⟩
  rename_i allowed
  simp at allowed
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simp [readCount, and_assoc, or_assoc, BitVec.le_def, ← BitVec.toNat_inj] at ok ⊢
    grind
  · refine .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, ?_⟩, rfl⟩
    grind

theorem Contract.sysCopyFileRange (address : BitVec 64) (source target : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 326#64)
          (input : (s.registers .rdi).setWidth 32 = source)
          (output : (s.registers .rdx).setWidth 32 = target)
          (mode : s.registers .rsi = 0#64 ∧ s.registers .r10 = 0#64 ∧
            (s.registers .r9).setWidth 32 = 0#32)
          (files : s.files.distinctRegular source target = true), True
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let count := s.registers .r8
        let unread := s.files.unread source
        (∃ rcx r11 returned,
          (s.files.readable source = true ∧ s.files.writable target = true ∧ s.files.appending target = false ∧
            returned ≤ count ∧ returned ≤ 0x7fffffffffffffff#64 ∧ returned.toNat ≤ unread.length ∧
            (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            files := (s.files.consume source returned.toNat).put target (unread.take returned.toNat)
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
          (s.files.appending target = true → returned = 0xfffffffffffffff7#64)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, input, output, mode, files, _⟩ => ?_
  simp only [stepOp, number, input, output, mode, files, true_and, next,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, ⟨by decide, by intros; rfl⟩, rfl⟩
  rename_i allowed
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simpa [allowed, readCount, and_assoc, or_assoc, BitVec.le_def, ← BitVec.toNat_inj] using ok
  · exact .inr ⟨choice.rcx, choice.r11, _, ⟨choice.error.property, by simp [allowed]⟩, rfl⟩

theorem Contract.sysFadvise64 (address : BitVec 64) (descriptor : BitVec 32) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 221#64),
        (s.registers .rdi).setWidth 32 = descriptor
      changes _ _ := .all
      ensures := world.returning fun s t =>
        (∃ rcx r11, (s.files.descriptors descriptor ≠ none ∧ 0 ≤ (s.registers .rdx).toInt ∧
            (s.registers .r10).setWidth 32 ≤ 5#32) ∧
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) ∨
        (∃ rcx r11 returned, (syscallError returned = true ∧
            (returned = 0xfffffffffffffff7#64 ↔ s.files.descriptors descriptor = none)) ∧
          t = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
            status := .running (address + BitVec.ofNat 64 length) }) } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, file⟩ => ?_
  simp only [stepOp, number, file, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next closed => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [closed] <;> decide, rfl⟩
  rename_i present
  simp only [present, iff_false]
  split
  · next ok => exact .inl ⟨choice.rcx, choice.r11, ⟨present, ok.2⟩, rfl⟩
  · exact .inr ⟨choice.rcx, choice.r11, _, choice.errorExceptEBADF_isError, rfl⟩

theorem Contract.sysClockGettime (address : BitVec 64) {world : World} :
    Block (Op.at .syscall address length) {
      requires s := ∃ (number : s.registers .rax = 228#64)
          (clock : (s.registers .rdi).setWidth 32 ≤ 7#32),
        permits s.kernel Access.writable (s.registers .rsi) 16 = true
      changes _ _ := .all
      ensures := world.returning fun s t =>
        let time := s.registers .rsi
        ∃ rcx r11 bytes, (readLittleEndian bytes (time + 8#64) 8).toNat < 1000000000 ∧
          t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
            memory := s.memory.storeBytes time 16 bytes
            status := .running (address + BitVec.ofNat 64 length) } } world := by
  refine Block.of_syscall fun initial choice _ ⟨number, clock, writable⟩ => ?_
  simp only [stepOp, number, clock, writable, next, BitVec.reduceBEq, Bool.false_eq_true, decide_true,
    Bool.and_self, ↓reduceIte]
  by_cases small : (readLittleEndian choice.bytes (initial.registers .rsi + 8#64) 8).toNat < 1000000000
  · exact ⟨choice.rcx, choice.r11, choice.bytes, small, by simp [small]⟩
  · exact ⟨choice.rcx, choice.r11, fun _ => 0, by simp [readLittleEndian, List.range_succ], by simp [small]⟩

end Rivet
