module
public import Rivet.Laws.Block
public import Rivet.Laws.Files
public import Rivet.Laws.Operands
public import Rivet.Laws.Regions
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Memory
import all Rivet.Laws.Block
@[expose] public section
namespace Rivet

private theorem MachineState.writeOperand64_flags (state : MachineState) (operand : Operand)
    (value : BitVec 64) :
    (state.writeOperand64 operand value).carryFlag = state.carryFlag ∧
      (state.writeOperand64 operand value).zeroFlag = state.zeroFlag ∧
      (state.writeOperand64 operand value).signFlag = state.signFlag ∧
      (state.writeOperand64 operand value).overflowFlag = state.overflowFlag := by
  cases operand <;> simp [MachineState.writeOperand64, MachineState.writeRegister, MachineState.writeMemory]

private theorem MachineState.writeOperand64_setWidth (state : MachineState) (operand : Operand)
    (value : BitVec 64) (hasWidth : operand.width = some width) :
    state.writeOperand64 operand ((value.setWidth width.bits).setWidth 64) = state.writeOperand64 operand value := by
  cases operand <;> simp only [Operand.width, Option.some.injEq, reduceCtorEq] at hasWidth <;> subst hasWidth
  case memory width address =>
    simp only [MachineState.writeOperand64, MachineState.writeMemory, MachineState.mk.injEq, and_true,
      true_and]
    funext other
    simp only [Memory.storeBytes]
    split
    · next inside =>
      have offset : (other - address.evaluate state.registers).toNat < width.bytes := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr inside.1)]
        omega
      have bits : 2 ^ width.bits = 256 ^ width.bytes := by cases width <;> rfl
      have fits : value.toNat % 256 ^ width.bytes < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (by cases width <;> decide)
      unfold littleEndianAt
      apply Fin.ext
      simp only [BitVec.toNat_setWidth, bits, Nat.shiftRight_eq_div_pow, Nat.pow_mul, show 2 ^ 8 = 256 by rfl]
      rw [Nat.mod_eq_of_lt fits]
      generalize (other - address.evaluate state.registers).toNat = byte at offset ⊢
      obtain ⟨rest, split⟩ : ∃ rest, width.bytes = byte + (rest + 1) := ⟨width.bytes - byte - 1, by omega⟩
      rw [split, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_succ, Nat.mod_mul_left_mod]
    · rfl
  all_goals simp [MachineState.writeOperand64]

private theorem one {initial : MachineState} (fetched : InstructionAt initial.code address length instruction)
    (location : initial.status = .running address) (choice : ArbitraryValues) :
    step initial choice = stepOp instruction (address + BitVec.ofNat 64 length) initial choice := by
  simp only [step, location, fetched]

private theorem except_congr {t u s : MachineState} {c : Changes} (same : u.SameExceptCode s c)
    (registers : t.registers = u.registers := by rfl) (xmm : t.xmmRegisters = u.xmmRegisters := by rfl)
    (memory : t.memory = u.memory := by rfl) (kernel : t.kernel = u.kernel := by rfl)
    (files : t.files = u.files := by rfl) :
    t.SameExceptCode s c := fun code =>
  have same := same (by unfold MachineState.code at *; rwa [← memory, ← kernel])
  ⟨fun h register out => registers ▸ same.sameRegisters h register out,
    fun h register out => xmm ▸ same.sameXmm h register out,
    fun h address mapped away => memory ▸ same.sameMemory h address mapped away,
    fun h address kept => kernel ▸ same.sameAccess h address kept,
    fun h out => kernel ▸ same.sameKernel h out, fun h out => files ▸ same.sameFiles h out, code⟩

private theorem write_except (state : MachineState) (register : Reg) (value : BitVec 64) :
    (state.writeRegister register value).SameExceptCode state { registers := [register] } := fun code =>
  ⟨fun _ other out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem write_write_except (state : MachineState) (first second : Reg) (one two : BitVec 64) :
    ((state.writeRegister first one).writeRegister second two).SameExceptCode state { registers := [first, second] } := fun code =>
  ⟨fun _ other out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem outside_written {p address : BitVec 64} {n : Nat}
    (outside : ¬ (Internal.Region.written p n).Contains address) :
    ¬ (p.toNat ≤ address.toNat ∧ address.toNat < p.toNat + n) := by
  simp only [Region.Contains, Internal.Region.written, Internal.Region.root_base, Internal.Region.root_length] at outside
  have := address.isLt
  omega

private theorem store_except (state : MachineState) (base : BitVec 64) (length : Nat) (bytes : Memory) :
    ({ state with memory := state.memory.storeBytes base length bytes } : MachineState).SameExceptCode state
      { memory := [Internal.Region.written base length] } := fun code =>
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ away => ite_eq_right (outside_written (away _ List.mem_cons_self)),
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem writeXmm_except (state : MachineState) (destination : Xmm) (value : BitVec 128) :
    ({ state with xmmRegisters := fun register =>
        if register = destination then value else state.xmmRegisters register } : MachineState).SameExceptCode state
      { xmm := [destination] } := fun code =>
  ⟨fun _ _ _ => rfl, fun _ other out => by simp_all, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem push_except (state : MachineState) (value : BitVec 64) :
    ((state.writeMemory (state.registers .rsp - 8#64) .qword value).writeRegister .rsp
      (state.registers .rsp - 8#64)).SameExceptCode state
      { registers := [.rsp], memory := [Internal.Region.written (state.registers .rsp - 8#64) 8] } := fun code =>
  ⟨fun _ other out => by simp_all [MachineState.writeRegister, MachineState.writeMemory], fun _ _ _ => rfl,
    fun _ _ _ away => ite_eq_right (outside_written (away _ List.mem_cons_self)),
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem stored_except (state t : MachineState) (pointer : BitVec 64) (width : Width) (value : BitVec n)
    (written : List Reg) (registers : ∀ register, register ∉ written → t.registers register = state.registers register)
    (memory : t.memory = (state.writeMemory pointer width value).memory) (xmm : t.xmmRegisters = state.xmmRegisters)
    (kernel : t.kernel = state.kernel) (files : t.files = state.files) :
    t.SameExceptCode state { registers := written, memory := [Internal.Region.written pointer width.bytes] } := fun code =>
  ⟨fun _ => registers, fun _ _ _ => xmm ▸ rfl, fun _ _ _ away => memory ▸ ite_eq_right (outside_written (away _ List.mem_cons_self)),
    fun _ _ _ => kernel ▸ rfl,
    fun _ _ => kernel, fun _ _ => files, code⟩

private theorem writeOperand_except (state : MachineState) (width : Width) (destination : Operand)
    (value : BitVec width.bits) :
    (state.writeOperand width destination value).SameExceptCode state (destination.changes state) := by
  unfold MachineState.writeOperand MachineState.writeOperand64
  cases destination with
  | reg8 register | reg16 register | reg32 register | reg64 register => exact write_except _ _ _
  | memory width address => exact store_except _ _ _ _
  | immediate => exact fun _ => Internal.MachineState.SameExcept.refl

theorem Contract.movd (address : BitVec 64) (destination : Xmm) (source : Reg32)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.movd destination source)) :
    let value := ((initial.registers source.parent).setWidth 32).setWidth 128
    Internal.Reaches initial { xmm := [destination] } (· = { initial with
      xmmRegisters := fun register => if register = destination then value else initial.xmmRegisters register
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeXmm_except _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next]

theorem Contract.xmm (address : BitVec 64) (operation : XmmOp) (destination source : Xmm)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.xmm operation destination source)) :
    let value := operation.result (initial.xmmRegisters destination) (initial.xmmRegisters source)
    Internal.Reaches initial { xmm := [destination] } (· = { initial with
      xmmRegisters := fun register => if register = destination then value else initial.xmmRegisters register
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeXmm_except _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next]

theorem Contract.loadXmm (address : BitVec 64) (aligned : Bool)
    (destination : Xmm) (source : Address) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.loadXmm aligned destination source))
    (alignment : aligned = true → (source.evaluate initial.registers).toNat % 16 = 0)
    (readable : permits initial.kernel Access.readable (source.evaluate initial.registers) 16 = true) :
    let pointer := source.evaluate initial.registers
    let value := readLittleEndian initial.memory pointer 16
    Internal.Reaches initial { xmm := [destination] } (· = { initial with
      xmmRegisters := fun register => if register = destination then value else initial.xmmRegisters register
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeXmm_except _ _ _))
  intro choice
  rw [one fetched location choice]
  cases aligned <;> simp_all [stepOp, next]

theorem Contract.storeXmm (address : BitVec 64) (aligned : Bool)
    (destination : Address) (source : Xmm) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.storeXmm aligned destination source))
    (alignment : aligned = true → (destination.evaluate initial.registers).toNat % 16 = 0)
    (writable : permits initial.kernel Access.writable (destination.evaluate initial.registers) 16 = true) :
    let pointer := destination.evaluate initial.registers
    Internal.Reaches initial { memory := [Internal.Region.written pointer 16] } (· = { initial with
      memory := initial.memory.storeBytes pointer 16 (littleEndianAt (initial.xmmRegisters source) pointer)
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (store_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  cases aligned <;> simp_all [stepOp, next]

theorem Contract.lea (address : BitVec 64) (destination : Operand) (source : Address)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.lea destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validLea destination = true) :
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination
        ((source.evaluate initial.registers).setWidth width.bits) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next, valid, MachineState.writeOperand,
    MachineState.writeOperand64_setWidth initial destination _ hasWidth]

theorem Contract.movzx (address : BitVec 64) (destination : Reg32) (source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.movzx destination source))
    (width : Width := match source.width with
      | some width => width
      | none => .qword)
    (hasWidth : source.width = some width)
    (valid : width = .byte ∨ width = .word)
    (readable : initial.canRead source = true) :
    Internal.Reaches initial { registers := [destination.parent] } (· = { initial.writeRegister destination.parent ((initial.readOperand width source).setWidth 64) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_except _ _ _))
  intro choice
  rw [one fetched location choice]
  have encoded : (source.width == some .byte || source.width == some .word) = true := by
    rcases valid with rfl | rfl <;> simp [hasWidth]
  have extended : ((initial.readOperand64 source).setWidth width.bits).setWidth 64 = initial.readOperand64 source := by
    rcases valid with rfl | rfl <;> cases source <;> simp_all [MachineState.readOperand64]
  simp [stepOp, encoded, readable, next, MachineState.writeRegister, MachineState.readOperand, extended]

private theorem signExtend_eq_add (value : BitVec w) (positive : 0 < w) (wider : w ≤ v) :
    value.signExtend v = value.setWidth v +
      if value < BitVec.ofNat w (2 ^ (w - 1)) then 0 else BitVec.ofNat v (2 ^ v - 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  have half : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have below : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) wider
  have small := value.isLt
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : value.toNat < 2 ^ v)]
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt half]
  by_cases high : 2 ^ (w - 1) ≤ value.toNat
  · simp only [high, Nat.not_lt.mpr high, decide_true, ite_true, ite_false, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ v - 2 ^ w < 2 ^ v)]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp [high, Nat.lt_of_not_le high, Nat.mod_eq_of_lt (by omega : value.toNat < 2 ^ v)]

private theorem setWidth_signExtend (value : BitVec w) (narrower : v ≤ 64) :
    (value.signExtend 64).setWidth v = value.signExtend v := by
  ext i inside
  simp [BitVec.getElem_signExtend, BitVec.getElem_setWidth, show i < 64 by omega]

theorem Contract.movsx (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.movsx destination source))
    (width : Width := match source.width with
      | some width => width
      | none => .qword)
    (target : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : source.width = some width)
    (hasTarget : destination.width = some target)
    (valid : validMovsx destination source = true)
    (readable : initial.canRead source = true) :
    let value := initial.readOperand width source
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand target destination
        (value.setWidth target.bits + if value < BitVec.ofNat width.bits (2 ^ (width.bits - 1)) then 0
          else BitVec.ofNat target.bits (2 ^ target.bits - 2 ^ width.bits)) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  intro value
  have wider : width.bits ≤ target.bits ∧ target.bits ≤ 64 := by
    cases destination <;> cases width <;> simp_all [validMovsx, Operand.width] <;> subst target <;> decide
  rw [← signExtend_eq_add _ (by cases width <;> decide) wider.1]
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, Bool.and_self, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand, MachineState.writeOperand, value]
  rw [← setWidth_signExtend _ wider.2, MachineState.writeOperand64_setWidth initial destination _ hasTarget]

private theorem binary (operation : BinaryOp) (address : BitVec 64)
    (destination source : Operand) (initial : MachineState) (width : Width)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary operation destination source))
    (hasWidth : destination.width = some width)
    (valid : validBinary operation destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : (!operation.writes || initial.canWrite destination) = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := operation.result left right initial.carryFlag
    let updated := if operation.writes then initial.writeOperand width destination result else initial
    Internal.Reaches initial (if operation.writes then destination.changes initial else {}) (· = { updated with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := operation.carry left right result initial.carryFlag,
      overflowFlag := operation.overflow left right result initial.carryFlag, signFlag := result.msb }) := by
  apply Block.of_step (by rintro _ rfl; by_cases writes : operation.writes = true <;> simp only [writes, ↓reduceIte] <;>
    first | exact except_congr (writeOperand_except _ _ _ _) | exact except_congr fun _ => Internal.MachineState.SameExcept.refl)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, MachineState.binary, valid, leftReadable, rightReadable, writable,
    Bool.true_and, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, MachineState.readOperand, MachineState.writeOperand]
  cases operation <;>
    simp [BinaryOp.writes, next]

private theorem sub_beq_zero (left right : BitVec width) :
    (left - right == 0#width) = (left == right) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

theorem Contract.add (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .add destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .add destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left + right
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := result < left, overflowFlag := left.saddOverflow right,
      signFlag := result.msb }) := by
  exact binary .add address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.adc (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .adc destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .adc destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left + right + (if initial.carryFlag then 1#width.bits else 0#width.bits)
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := result < left || (initial.carryFlag && result == left),
      overflowFlag := result.toInt != left.toInt + right.toInt + (if initial.carryFlag then 1 else 0),
      signFlag := result.msb }) := by
  exact binary .adc address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.sub (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .sub destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .sub destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left - right
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := left < right, overflowFlag := left.ssubOverflow right,
      signFlag := result.msb }) := by
  exact binary .sub address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.sbb (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .sbb destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .sbb destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left - right - (if initial.carryFlag then 1#width.bits else 0#width.bits)
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := left < right || (initial.carryFlag && left == right),
      overflowFlag := result.toInt != left.toInt - right.toInt - (if initial.carryFlag then 1 else 0),
      signFlag := result.msb }) := by
  exact binary .sbb address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.cmp (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .cmp destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .cmp destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left - right
    Internal.Reaches initial {} (· = { initial with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := left == right,
      carryFlag := left < right, overflowFlag := left.ssubOverflow right,
      signFlag := result.msb }) := by
  simpa only [BinaryOp.writes, Bool.false_eq_true, ite_false, BinaryOp.result, BinaryOp.carry, BinaryOp.overflow,
    sub_beq_zero] using
    binary .cmp address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable (by rfl)

theorem Contract.test (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .test destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .test destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left &&& right
    Internal.Reaches initial {} (· = { initial with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := false, overflowFlag := false, signFlag := result.msb }) := by
  exact binary .test address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable (by rfl)

theorem Contract.and (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .and destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .and destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left &&& right
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := false, overflowFlag := false, signFlag := result.msb }) := by
  exact binary .and address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.or (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .or destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .or destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left ||| right
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := false, overflowFlag := false, signFlag := result.msb }) := by
  exact binary .or address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.xor (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.binary .xor destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validBinary .xor destination source = true)
    (leftReadable : initial.canRead destination = true)
    (rightReadable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    let left := initial.readOperand width destination
    let right := initial.readOperand width source
    let result := left ^^^ right
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := false, overflowFlag := false, signFlag := result.msb }) := by
  exact binary .xor address destination source initial width location fetched hasWidth valid
      leftReadable rightReadable writable

theorem Contract.imul (address : BitVec 64) (destination source : Operand)
    (immediate : Option Int) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.imul destination source immediate))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validImul destination source immediate = true)
    (readable : initial.canRead source = true) :
    let sourceValue := initial.readOperand width source
    let multiplier : BitVec width.bits := match immediate with
      | none => initial.readOperand width destination
      | some value => BitVec.ofInt width.bits value
    let product := sourceValue.toInt * multiplier.toInt
    let result := sourceValue * multiplier
    Internal.Reaches initial (destination.changes initial) (fun final => ∃ sign zero : Bool,
      final = { initial.writeOperand width destination result with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := result.toInt != product, overflowFlag := result.toInt != product,
        signFlag := sign, zeroFlag := zero }) := by
  apply Block.of_step (by rintro _ ⟨_, _, rfl⟩; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  refine ⟨choice.signFlag, choice.zeroFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, Bool.true_and, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand,
    MachineState.writeOperand]
  cases immediate <;> rfl

private theorem toNat_beq_zero (value : BitVec w) : (value.toNat == 0) = (value == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro equal; exact BitVec.eq_of_toNat_eq equal
  · intro equal; rw [equal]; rfl

theorem Contract.mul (address : BitVec 64) (signed : Bool) (source : Reg) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.mul signed source)) :
    let low := initial.registers .rax * initial.registers source
    let product := if signed then (initial.registers .rax).signExtend 128 * (initial.registers source).signExtend 128
      else (initial.registers .rax).setWidth 128 * (initial.registers source).setWidth 128
    let high := (product >>> 64).setWidth 64
    let wide := if signed then product != low.signExtend 128 else high != 0#64
    Internal.Reaches initial { registers := [.rax, .rdx] } (fun final => ∃ sign zero : Bool,
      final = { (initial.writeRegister .rax low).writeRegister .rdx high with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := wide, overflowFlag := wide, signFlag := sign, zeroFlag := zero }) := by
  apply Block.of_step (by rintro _ ⟨_, _, rfl⟩; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  refine ⟨choice.signFlag, choice.zeroFlag, ?_⟩
  rw [one fetched location choice]
  simp [stepOp, next, MachineState.writeRegister]

theorem Contract.cqo (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .cqo) :
    Internal.Reaches initial { registers := [.rdx] } (· = {
      initial.writeRegister .rdx ((initial.registers .rax).sshiftRight 63) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_except _ _ _))
  intro choice
  rw [one fetched location choice]
  rfl

theorem Contract.div (address : BitVec 64) (source : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.div source))
    (width : Width := match source.width with
      | some width => width
      | none => .qword)
    (hasWidth : source.width = some width)
    (valid : width = .dword ∨ width = .qword)
    (readable : initial.canRead source = true)
    (fits : (initial.registers .rdx).setWidth width.bits < initial.readOperand width source) :
    let divisor := (initial.readOperand width source).toNat
    let dividend := ((initial.registers .rdx).setWidth width.bits).toNat * 2^width.bits +
      ((initial.registers .rax).setWidth width.bits).toNat
    Internal.Reaches initial { registers := [.rax, .rdx] } (fun final => ∃ carry overflow sign zero : Bool,
      final = { (initial.writeRegister .rax (BitVec.ofNat 64 (dividend / divisor))).writeRegister .rdx
          (BitVec.ofNat 64 (dividend % divisor)) with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := carry, overflowFlag := overflow, signFlag := sign, zeroFlag := zero }) := by
  apply Block.of_step (by rintro _ ⟨_, _, _, _, rfl⟩; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  refine ⟨choice.carryFlag, choice.overflowFlag, choice.signFlag, choice.zeroFlag, ?_⟩
  rw [one fetched location choice]
  have encoded : (some width == some .dword || some width == some .qword) = true := by
    rcases valid with rfl | rfl <;> rfl
  rw [MachineState.readOperand, BitVec.lt_def] at fits
  simp only [stepOp]
  rw [hasWidth]
  simp only [Option.getD_some, encoded, readable, fits, decide_true, Bool.and_self, ↓reduceIte, next,
    MachineState.readOperand]

theorem Contract.idiv (address : BitVec 64) (source : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.idiv source))
    (width : Width := match source.width with
      | some width => width
      | none => .qword)
    (hasWidth : source.width = some width)
    (valid : width = .dword ∨ width = .qword)
    (readable : initial.canRead source = true)
    (nonzero : (initial.readOperand width source).toInt ≠ 0)
    (fits :
      let dividend := ((initial.registers .rdx).setWidth width.bits ++
        (initial.registers .rax).setWidth width.bits).toInt
      let quotient := dividend.tdiv (initial.readOperand width source).toInt
      (BitVec.ofInt width.bits quotient).toInt = quotient) :
    let dividend := ((initial.registers .rdx).setWidth width.bits ++
      (initial.registers .rax).setWidth width.bits).toInt
    let divisor := (initial.readOperand width source).toInt
    let quotient := BitVec.ofInt width.bits (dividend.tdiv divisor)
    let remainder := BitVec.ofInt width.bits (dividend.tmod divisor)
    Internal.Reaches initial { registers := [.rax, .rdx] } (fun final => ∃ carry overflow sign zero : Bool,
      final = { (initial.writeRegister .rax (quotient.setWidth 64)).writeRegister .rdx (remainder.setWidth 64) with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := carry, overflowFlag := overflow, signFlag := sign, zeroFlag := zero }) := by
  apply Block.of_step (by rintro _ ⟨_, _, _, _, rfl⟩; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  refine ⟨choice.carryFlag, choice.overflowFlag, choice.signFlag, choice.zeroFlag, ?_⟩
  rw [one fetched location choice]
  have encoded : (some width == some .dword || some width == some .qword) = true := by
    rcases valid with rfl | rfl <;> rfl
  simp only [stepOp]
  unfold MachineState.readOperand at fits nonzero ⊢
  rw [hasWidth, ite_eq_left]
  · rfl
  simp only [Option.getD_some, encoded, readable, Bool.and_eq_true, true_and, bne_iff_ne, beq_iff_eq]
  exact ⟨nonzero, fits⟩

theorem Contract.tzcnt (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.tzcnt destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validConditionalMove destination source = true)
    (readable : initial.canRead source = true) :
    let value := initial.readOperand width source
    let result := value.ctz
    Internal.Reaches initial (destination.changes initial) (fun final => ∃ sign overflow : Bool,
      final = { initial.writeOperand width destination result with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := value == 0#width.bits, zeroFlag := result == 0#width.bits,
        signFlag := sign, overflowFlag := overflow }) := by
  apply Block.of_step (by rintro _ ⟨_, _, rfl⟩; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  refine ⟨choice.signFlag, choice.overflowFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, Bool.true_and, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand,
    MachineState.writeOperand, toNat_beq_zero]
  rfl

theorem Contract.bsr (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.bsr destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validConditionalMove destination source = true)
    (readable : initial.canRead source = true) :
    let value := initial.readOperand width source
    Internal.Reaches initial (destination.changes initial) (fun final => ∃ carry sign overflow : Bool,
      final = if value = 0#width.bits then
          { initial with
            status := .running (address + BitVec.ofNat 64 length)
            zeroFlag := true, carryFlag := carry, signFlag := sign, overflowFlag := overflow }
        else
          { initial.writeOperand width destination (BitVec.ofNat width.bits (width.bits - 1 - value.clz.toNat)) with
            status := .running (address + BitVec.ofNat 64 length)
            zeroFlag := false, carryFlag := carry, signFlag := sign, overflowFlag := overflow }) := by
  apply Block.of_step (by
    rintro _ ⟨_, _, _, rfl⟩
    split
    · exact except_congr fun _ => Internal.MachineState.SameExcept.refl
    · exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  refine ⟨choice.carryFlag, choice.signFlag, choice.overflowFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, Bool.true_and, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand, MachineState.writeOperand, toNat_beq_zero]
  by_cases zero : (initial.readOperand64 source).setWidth width.bits = 0#width.bits <;> simp [zero]

theorem Contract.bt (address : BitVec 64) (base index : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.bt base index))
    (width : Width := match base.width with
      | some width => width
      | none => .qword)
    (hasWidth : base.width = some width)
    (valid : validBt base index = true) :
    Internal.Reaches initial {} (fun final => ∃ sign overflow : Bool, final = { initial with
      status := .running (address + BitVec.ofNat 64 length)
      carryFlag := (initial.readOperand width base).getLsbD ((initial.readOperand width index).toNat % width.bits)
      signFlag := sign, overflowFlag := overflow }) := by
  apply Block.of_step (by rintro _ ⟨_, _, rfl⟩; exact except_congr fun _ => Internal.MachineState.SameExcept.refl)
  intro choice
  refine ⟨choice.signFlag, choice.overflowFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand]

theorem Contract.cmpxchg (address : BitVec 64) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.cmpxchg destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validCmpxchg destination source = true)
    (readable : initial.canRead destination = true)
    (writable : initial.canWrite destination = true) :
    let accumulator := initial.readOperand width width.accumulator
    let value := initial.readOperand width destination
    Internal.Reaches initial { destination.changes initial with registers := .rax :: (destination.changes initial).registers }
      (· = if accumulator = value then
          { initial.writeOperand width destination (initial.readOperand width source) with
            status := .running (address + BitVec.ofNat 64 length)
            zeroFlag := true, carryFlag := false, overflowFlag := false, signFlag := false }
        else
          { initial.writeOperand width width.accumulator value with
            status := .running (address + BitVec.ofNat 64 length)
            zeroFlag := false, carryFlag := accumulator < value, overflowFlag := accumulator.ssubOverflow value,
            signFlag := (accumulator - value).msb }) := by
  apply Block.of_step (by
    rintro _ rfl
    split
    · intro code
      have kept := writeOperand_except initial width destination (initial.readOperand width source) code
      exact ⟨fun h r out => kept.sameRegisters h r fun listed => out (.tail _ listed), kept.sameXmm,
        kept.sameMemory, kept.sameAccess, kept.sameKernel, kept.sameFiles, kept.sameCode⟩
    · intro code
      have kept := writeOperand_except initial width width.accumulator (initial.readOperand width destination) code
      cases width <;> exact ⟨fun _ r out => kept.sameRegisters rfl r
          (by simp_all [Width.accumulator, Operand.changes, Reg8.parent, Reg16.parent, Reg32.parent]),
        fun _ r _ => kept.sameXmm rfl r (by simp [Width.accumulator, Operand.changes]),
        fun _ _ _ _ => kept.sameMemory rfl _ ⟨nofun, nofun⟩ nofun,
        fun _ _ _ => kept.sameAccess rfl _ ⟨nofun, nofun⟩,
        fun _ _ => kept.sameKernel rfl rfl, fun _ _ => kept.sameFiles rfl rfl, kept.sameCode⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, writable, Bool.and_self, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand, MachineState.writeOperand]
  by_cases equal : (initial.readOperand64 width.accumulator).setWidth width.bits =
      (initial.readOperand64 destination).setWidth width.bits
  · simp [equal, MachineState.writeOperand64_setWidth initial destination _ hasWidth, BitVec.ssubOverflow_eq]
  · simp [equal]

theorem Contract.shift (address : BitVec 64) (operation : ShiftOp)
    (destination count : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.shift operation destination count))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validShift destination count = true) :
    let amount : Nat := (initial.readOperand .byte count).toNat % if width = .qword then 64 else 32
    let value := initial.readOperand width destination
    let result : BitVec width.bits := match operation with
      | .shl => value <<< amount
      | .shr => value >>> amount
      | .sar => value.sshiftRight amount
    Internal.Reaches initial (destination.changes initial) (fun final => ∃ carry overflow : Bool,
      final = { initial.writeOperand width destination result with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := if amount = 0 then initial.carryFlag else match operation with
          | .shl => if amount < width.bits then value.getLsbD (width.bits - amount) else carry
          | .shr => if amount < width.bits then value.getLsbD (amount - 1) else carry
          | .sar => value.getLsbD (min (amount - 1) (width.bits - 1))
        zeroFlag := if amount = 0 then initial.zeroFlag else result == 0#width.bits
        signFlag := if amount = 0 then initial.signFlag else result.msb
        overflowFlag := if amount = 0 then initial.overflowFlag else if amount = 1 then
            (match operation with | .shl => result.msb != value.msb | .shr => value.msb | .sar => false)
          else overflow }) := by
  apply Block.of_step (by rintro _ ⟨_, _, rfl⟩; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  refine ⟨choice.carryFlag, choice.overflowFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, MachineState.readOperand, MachineState.writeOperand, beq_iff_eq]
  generalize ((initial.readOperand64 count).setWidth 8).toNat % (if width = .qword then 64 else 32) = amount
  by_cases zero : amount = 0
  · cases operation <;> simp [zero, next, MachineState.writeOperand64_flags]
  · cases operation <;> simp only [toNat_beq_zero] <;> simp [zero, next]

theorem Contract.rotate (address : BitVec 64) (operation : RotateOp)
    (destination count : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.rotate operation destination count))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validShift destination count = true) :
    let amount : Nat := (initial.readOperand .byte count).toNat % if width = .qword then 64 else 32
    let value := initial.readOperand width destination
    let result : BitVec width.bits := match operation with
      | .rol => value.rotateLeft amount
      | .ror => value.rotateRight amount
    let carry := match operation with | .rol => result.getLsbD 0 | .ror => result.msb
    Internal.Reaches initial (destination.changes initial) (fun final => ∃ overflow : Bool,
      final = { initial.writeOperand width destination result with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := if amount = 0 then initial.carryFlag else carry
        overflowFlag := if amount = 0 then initial.overflowFlag else if amount = 1 then
            (match operation with | .rol => result.msb != carry | .ror => result.msb != result.getMsbD 1)
          else overflow }) := by
  apply Block.of_step (by rintro _ ⟨_, rfl⟩; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  refine ⟨choice.overflowFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, MachineState.readOperand, MachineState.writeOperand, beq_iff_eq]
  generalize ((initial.readOperand64 count).setWidth 8).toNat % (if width = .qword then 64 else 32) = amount
  by_cases zero : amount = 0
  · cases operation <;> simp [zero, next, MachineState.writeOperand64_flags]
  · cases operation <;> simp [zero, next, MachineState.writeOperand64_flags]

theorem Contract.not (address : BitVec 64) (destination : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.not destination))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (readable : initial.canRead destination = true)
    (writable : initial.canWrite destination = true) :
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination (-initial.readOperand width destination - 1#width.bits) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  rw [← BitVec.not_eq_neg_add]
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  have narrow : width.bits ≤ 64 := by cases width <;> decide
  simp [stepOp, readable, writable, next, MachineState.readOperand, MachineState.writeOperand,
    ← BitVec.setWidth_not narrow, MachineState.writeOperand64_setWidth initial destination _ hasWidth]

theorem Contract.neg (address : BitVec 64) (destination : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.neg destination))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (readable : initial.canRead destination = true)
    (writable : initial.canWrite destination = true) :
    let value := initial.readOperand width destination
    let result := 0#width.bits - value
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := 0#width.bits < value, overflowFlag := (0#width.bits).ssubOverflow value,
      signFlag := result.msb }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, readable, writable, Bool.and_self, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand, MachineState.writeOperand]

theorem Contract.setcc (address : BitVec 64) (condition : Condition) (destination : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.setcc condition destination))
    (valid : destination.width = some .byte)
    (writable : initial.canWrite destination = true) :
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand .byte destination (if condition.holds initial then 1#8 else 0#8) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  have narrowed : ((if condition.holds initial then 1 else 0 : BitVec 64).setWidth 8) =
      if condition.holds initial then 1#8 else 0#8 := by split <;> rfl
  simp only [stepOp, valid, writable, MachineState.writeOperand, ← narrowed,
    MachineState.writeOperand64_setWidth initial destination _ valid]
  simp [next]

theorem Contract.cmovcc (address : BitVec 64) (condition : Condition) (destination source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.cmovcc condition destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validConditionalMove destination source = true)
    (readable : initial.canRead source = true) :
    let value := if condition.holds initial then initial.readOperand width source
      else initial.readOperand width destination
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination value with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, Bool.and_self, ite_true, MachineState.readOperand,
    MachineState.writeOperand, ← apply_ite (BitVec.setWidth width.bits),
    MachineState.writeOperand64_setWidth initial destination _ hasWidth]
  simp [next]

theorem Contract.inc (address : BitVec 64) (destination : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.inc destination))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (readable : initial.canRead destination = true)
    (writable : initial.canWrite destination = true) :
    let value := initial.readOperand width destination
    let result := value + 1#width.bits
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      signFlag := result.msb, overflowFlag := value.saddOverflow 1#width.bits }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, readable, writable, Bool.and_self, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand,
    MachineState.writeOperand, toNat_beq_zero]
  rfl

theorem Contract.dec (address : BitVec 64) (destination : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.dec destination))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (readable : initial.canRead destination = true)
    (writable : initial.canWrite destination = true) :
    let value := initial.readOperand width destination
    let result := value - 1#width.bits
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      signFlag := result.msb, overflowFlag := value.ssubOverflow 1#width.bits }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, readable, writable, Bool.and_self, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, next, MachineState.readOperand,
    MachineState.writeOperand, toNat_beq_zero]
  rfl

theorem Contract.nop (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .nop) :
    Internal.Reaches initial {} (· = { initial with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.SameExcept.refl)
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next]

theorem Contract.jmp (address : BitVec 64) (target : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.jmp target))
    (valid : target.width.getD .qword = .qword)
    (readable : initial.canRead target = true) :
    Internal.Reaches initial {} (· = { initial with status := .running (initial.readOperand .qword target) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.SameExcept.refl)
  intro choice
  rw [one fetched location choice]
  simp [stepOp, valid, readable, MachineState.readOperand]

theorem Contract.jcc (address : BitVec 64) (condition : Condition) (target : BitVec 64)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.jcc condition target)) :
    Internal.Reaches initial {} (· = if condition.holds initial then { initial with status := .running target }
      else { initial with status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by
    rintro _ rfl
    split <;> exact except_congr fun _ => Internal.MachineState.SameExcept.refl)
  intro choice
  rw [one fetched location choice]
  rfl

theorem Contract.push (address : BitVec 64) (source : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.push source))
    (valid : source.width.getD .qword = .qword)
    (readable : initial.canRead source = true)
    (writable : permits initial.kernel Access.writable (initial.registers .rsp - 8#64) 8 = true) :
    Internal.Reaches initial { registers := [.rsp], memory := [Internal.Region.written (initial.registers .rsp - 8#64) 8] } (· = {
      (initial.writeMemory (initial.registers .rsp - 8#64) .qword (initial.readOperand .qword source)).writeRegister
        .rsp (initial.registers .rsp - 8#64) with status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (push_except _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, valid, readable, writable, beq_self_eq_true, Bool.and_self, ite_true]
  simp [next, MachineState.writeRegister, MachineState.writeMemory, MachineState.readOperand]

theorem Contract.pop (address : BitVec 64) (destination : Reg) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.pop destination))
    (readable : permits initial.kernel Access.readable (initial.registers .rsp) 8 = true) :
    Internal.Reaches initial { registers := [.rsp, destination] } (· = {
      (initial.writeRegister .rsp (initial.registers .rsp + 8#64)).writeRegister destination
        (readLittleEndian initial.memory (initial.registers .rsp) 8) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, readable, next, MachineState.writeRegister]

theorem Contract.call (address : BitVec 64) (target : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.call target))
    (valid : target.width.getD .qword = .qword)
    (readable : initial.canRead target = true)
    (writable : permits initial.kernel Access.writable (initial.registers .rsp - 8#64) 8 = true) :
    Internal.Reaches initial { registers := [.rsp], memory := [Internal.Region.written (initial.registers .rsp - 8#64) 8] } (· = {
      (initial.writeMemory (initial.registers .rsp - 8#64) .qword
        (address + BitVec.ofNat 64 length)).writeRegister .rsp (initial.registers .rsp - 8#64) with
      status := .running (initial.readOperand .qword target) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (push_except _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, valid, readable, writable, MachineState.readOperand]

theorem Contract.ret (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .ret)
    (readable : permits initial.kernel Access.readable (initial.registers .rsp) 8 = true) :
    Internal.Reaches initial { registers := [.rsp] } (· = { initial.writeRegister .rsp (initial.registers .rsp + 8#64) with
      status := .running (readLittleEndian initial.memory (initial.registers .rsp) 8) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_except _ _ _))
  intro choice
  rw [one fetched location choice]
  simp_all [MachineState.writeRegister, stepOp]

theorem Contract.leave (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .leave)
    (readable : permits initial.kernel Access.readable (initial.registers .rbp) 8 = true) :
    Internal.Reaches initial { registers := [.rsp, .rbp] } (· = {
      (initial.writeRegister .rsp (initial.registers .rbp + 8#64)).writeRegister .rbp
        (readLittleEndian initial.memory (initial.registers .rbp) 8) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, readable, next, MachineState.writeRegister]

private theorem permits_prefix (allowed : permits kernel test base size = true) (within : part ≤ size) :
    permits kernel test base part = true := by
  rw [Internal.permits_iff] at *
  exact ⟨by omega, fun address low high => allowed.2 address low (by omega)⟩

private theorem permits_element {width : Width} (allowed : permits kernel test base
      ((if repeated then count.toNat else 1) * width.bytes) = true)
    (left : ¬(repeated = true ∧ count = 0#64)) : permits kernel test base width.bytes = true := by
  refine permits_prefix allowed ?_
  have : 0 < count.toNat ∨ repeated = false := by
    cases repeated <;> simp_all [← BitVec.toNat_inj]
    omega
  split <;> rcases this with _ | _ <;> simp_all
  exact Nat.le_mul_of_pos_left _ ‹_›

-- With REP, the contract requires permission for the remaining range. Each step stores at most one element.
theorem Contract.stos (address : BitVec 64) (width : Width) (repeated : Bool) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.stos width repeated))
    (writable : permits initial.kernel Access.writable (initial.registers .rdi)
      ((if repeated then (initial.registers .rcx).toNat else 1) * width.bytes) = true) :
    let count := initial.registers .rcx
    let pointer := initial.registers .rdi
    let stored := (initial.writeMemory pointer width (initial.registers .rax)).writeRegister .rdi
      (pointer + BitVec.ofNat 64 width.bytes)
    Internal.Reaches initial { registers := [.rdi, .rcx], memory := [Internal.Region.written pointer width.bytes] }
      (· = if repeated = true ∧ count = 0#64 then { initial with status := .running (address + BitVec.ofNat 64 length) }
        else if repeated then { stored.writeRegister .rcx (count - 1#64) with
          status := .running (if count = 1#64 then address + BitVec.ofNat 64 length else address) }
        else { stored with status := .running (address + BitVec.ofNat 64 length) }) := by
  intro count pointer stored
  apply Block.of_step (by
    rintro _ rfl
    split
    · exact except_congr fun _ => Internal.MachineState.SameExcept.refl
    · split
      · exact except_congr (stored_except _ (stored.writeRegister .rcx (count - 1#64)) _ _ _ _
          (fun _ out => by simp_all [stored, MachineState.writeRegister, MachineState.writeMemory]) rfl rfl rfl rfl)
      · exact except_congr (stored_except _ stored _ _ _ _
          (fun _ out => by simp_all [stored, MachineState.writeRegister, MachineState.writeMemory]) rfl rfl rfl rfl))
  intro choice
  rw [one fetched location choice]
  by_cases empty : repeated = true ∧ count = 0#64
  · simp [stepOp, empty, count, next]
  · have element := permits_element writable empty
    simp only [stepOp, Bool.and_eq_true, beq_iff_eq, empty, ↓reduceIte, element, stored, pointer, count, next]
    cases repeated
    · rfl
    · have left : initial.registers .rcx ≠ 0#64 := fun zero => empty ⟨rfl, zero⟩
      by_cases one : initial.registers .rcx = 1#64 <;> simp [one, left, location, MachineState.writeRegister, MachineState.writeMemory]

theorem Contract.movs (address : BitVec 64) (width : Width) (repeated : Bool) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.movs width repeated))
    (readable : permits initial.kernel Access.readable (initial.registers .rsi)
      ((if repeated then (initial.registers .rcx).toNat else 1) * width.bytes) = true)
    (writable : permits initial.kernel Access.writable (initial.registers .rdi)
      ((if repeated then (initial.registers .rcx).toNat else 1) * width.bytes) = true) :
    let count := initial.registers .rcx
    let pointer := initial.registers .rdi
    let source := initial.registers .rsi
    let stored := ((initial.writeMemory pointer width (readLittleEndian initial.memory source width.bytes)).writeRegister .rsi
      (source + BitVec.ofNat 64 width.bytes)).writeRegister .rdi (pointer + BitVec.ofNat 64 width.bytes)
    Internal.Reaches initial { registers := [.rsi, .rdi, .rcx], memory := [Internal.Region.written pointer width.bytes] }
      (· = if repeated = true ∧ count = 0#64 then { initial with status := .running (address + BitVec.ofNat 64 length) }
        else if repeated then { stored.writeRegister .rcx (count - 1#64) with
          status := .running (if count = 1#64 then address + BitVec.ofNat 64 length else address) }
        else { stored with status := .running (address + BitVec.ofNat 64 length) }) := by
  intro count pointer source stored
  apply Block.of_step (by
    rintro _ rfl
    split
    · exact except_congr fun _ => Internal.MachineState.SameExcept.refl
    · split
      · exact except_congr (stored_except _ (stored.writeRegister .rcx (count - 1#64)) _ _ _ _
          (fun _ out => by simp_all [stored, MachineState.writeRegister, MachineState.writeMemory]) rfl rfl rfl rfl)
      · exact except_congr (stored_except _ stored _ _ _ _
          (fun _ out => by simp_all [stored, MachineState.writeRegister, MachineState.writeMemory]) rfl rfl rfl rfl))
  intro choice
  rw [one fetched location choice]
  by_cases empty : repeated = true ∧ count = 0#64
  · simp [stepOp, empty, count, next]
  · have element := permits_element writable empty
    simp only [stepOp, Bool.and_eq_true, beq_iff_eq, empty, ↓reduceIte, permits_element readable empty, element,
      Bool.and_self, stored, source, pointer, count, next]
    cases repeated
    · rfl
    · have left : initial.registers .rcx ≠ 0#64 := fun zero => empty ⟨rfl, zero⟩
      by_cases one : initial.registers .rcx = 1#64 <;> simp [one, left, location, MachineState.writeRegister, MachineState.writeMemory]

theorem Contract.sysExitGroup (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 231#64) :
    Internal.Reaches initial {} (· = { initial with
      status := .exited ((initial.registers .rdi).setWidth 8) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.SameExcept.refl)
  intro choice
  rw [one fetched location choice]
  simp [stepOp, number]

theorem Contract.sysWrite (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState) (world : World)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 1#64)
    (named : (initial.registers .rdi).setWidth 32 = descriptor)
    (readable : permits initial.kernel Access.readable (initial.registers .rsi) (initial.registers .rdx).toNat = true)
    (ready : initial.files.writeReady descriptor (initial.registers .rdx).toNat = true) :
    let buffer := initial.registers .rsi
    let count := initial.registers .rdx
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        (initial.files.writable descriptor = true ∧ returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧
          (count = 0#64 ∨ returned ≠ 0#64) ∧ (initial.files.isPipe descriptor = true → returned = count)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := initial.files.put descriptor (readSlice initial.memory buffer returned.toNat)
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (initial.files.writable descriptor = true → world.writeError initial.files descriptor returned) ∧
          (initial.files.writable descriptor = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) world := by
  apply Block.of_stepIn (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice allowed
  specialize allowed address length location fetched (.inl number)
  rw [one fetched location choice] at allowed ⊢
  subst named
  simp only [stepOp, number, ready, Bool.not_true, readable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] at allowed ⊢
  by_cases access : initial.files.writable ((initial.registers .rdi).setWidth 32) = true
  case neg =>
    exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64,
      by simp [syscallError, access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at allowed ⊢
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simp only [writeCount, Bool.and_eq_true, decide_eq_true_eq] at ok
    simpa [access, and_assoc, BitVec.le_def, ← BitVec.toNat_inj] using ok
  · next no =>
    simp only [ite_eq_right no] at allowed
    let returned := if syscallError choice.returned then choice.returned else 0xfffffffffffffffb#64
    have failed : syscallError returned = true := by unfold returned; split <;> first | assumption | decide
    exact .inr ⟨choice.rcx, choice.r11, returned, ⟨failed, allowed (by simp) failed, by simp⟩, rfl⟩

theorem Contract.sysRead (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 0#64)
    (named : (initial.registers .rdi).setWidth 32 = descriptor)
    (writable : permits initial.kernel Access.writable (initial.registers .rsi) (initial.registers .rdx).toNat = true)
    (ready : initial.files.readReady descriptor (initial.registers .rdx).toNat = true) :
    let buffer := initial.registers .rsi
    let count := initial.registers .rdx
    let unread := initial.files.unread descriptor
    Internal.Reaches initial { registers := [.rax, .rcx, .r11]
                               memory := [Internal.Region.written buffer count.toNat]
                               files := true } (fun final =>
      (∃ rcx r11 returned,
        (initial.files.readable descriptor = true ∧ returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
          (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes buffer count.toNat
            (bytesAt (unread.take returned.toNat) buffer initial.memory)
          files := initial.files.consume descriptor returned.toNat
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (initial.files.readable descriptor = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory, fun _ _ _ => rfl,
          fun _ _ => rfl, fun _ out => by simp at out, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  subst named
  simp only [stepOp, number, ready, Bool.not_true, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases access : initial.files.readable ((initial.registers .rdi).setWidth 32) = true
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
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned,
        by simpa [access] using failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by simp <;> decide, rfl⟩

theorem Contract.sysMmap (address : BitVec 64) (access : Access) (size : Nat) (fixed : Bool) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 9#64)
    (flags : (if initial.registers .r10 == 0x22#64 then some false
      else if initial.registers .r10 == 0x32#64 then some true else none) = some fixed)
    (protection : Access.ofProtection (initial.registers .rdx) = some access)
    (sized : ((initial.registers .rsi).toNat + 4095) / 4096 * 4096 = size)
    (plain : permits initial.kernel (fun access => !access.executable) (initial.registers .rdi)
      (if fixed then size else 0) = true) :
    Internal.Reaches initial .all (fun final =>
      (∃ rcx r11 returned,
        ((if fixed then returned = initial.registers .rdi ∧ 0 < size ∧ 4096 ≤ returned.toNat ∧
            returned.toNat % 4096 = 0 ∧ returned.toNat + size ≤ 2^63
          else ∃ region, initial.kernel.FreshMapping region returned size) ∧ (initial.registers .r9 &&& 4095#64) = 0#64) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes returned size (fun _ => 0)
          kernel := initial.kernel.setAccess returned size access
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.SameExcept.all code
  intro choice
  rw [one fetched location choice]
  have r10 : (initial.registers .r10 == 0x32#64) = fixed ∧ (initial.registers .r10 == 0x22#64 || fixed) = true := by
    revert flags
    split <;> simp_all <;> split <;> simp_all
  have kept : (fixed && mmapFits size (initial.registers .r9) (initial.registers .rdi) &&
      !permits initial.kernel (fun access => !access.executable) (initial.registers .rdi) size) = false := by
    cases fixed <;> simp_all
  simp only [stepOp, number, r10, protection, sized, kept, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases allowed :
      mmapReturns initial.kernel fixed (initial.registers .rdi) size (initial.registers .r9) choice.returned
  · by_cases failed : 0xfffffffffffff001#64 ≤ choice.returned
    · refine .inr ⟨choice.rcx, choice.r11, choice.returned, ?_, by simp [allowed, failed]⟩
      simp [mmapReturns, mmapFits] at allowed
      rcases allowed with err | h
      · exact err
      · have := h.1.2; bv_omega
    · simp only [allowed, failed, ↓reduceIte]
      simp [mmapReturns, syscallError, mmapFits, failed] at allowed
      obtain ⟨⟨⟨⟨⟨positive, offsetAligned⟩, low⟩, aligned⟩, below⟩, landed⟩ := allowed
      refine .inl ⟨choice.rcx, choice.r11, choice.returned, ⟨?_, offsetAligned⟩, rfl⟩
      cases fixed
      · obtain ⟨_, unmapped⟩ := Internal.permits_iff.mp (by simpa using landed)
        have fits : choice.returned.toNat + size ≤ 2^64 := by omega
        exact ⟨Internal.Region.root choice.returned size fits, positive, low, aligned, below,
          Internal.Region.root_has .., Internal.Region.root_length .., fun other inside => by
          simpa [Internal.Region.root_base, Internal.Region.root_length] using unmapped other inside.1 inside.2⟩
      · exact ⟨by simpa using landed, positive, low, aligned, below⟩
  · cases fixed <;> simp only [allowed, Bool.false_eq_true, ↓reduceIte] <;>
      split <;> simp only [BitVec.reduceLE, ↓reduceIte] <;> exact .inr ⟨_, _, _, by decide, rfl⟩

theorem Contract.sysMprotect (address : BitVec 64) (access : Access) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 10#64)
    (protection : Access.ofProtection (initial.registers .rdx) = some access)
    (aligned : (initial.registers .rdi).toNat % 4096 = 0)
    (sized : ((initial.registers .rsi).toNat + 4095) / 4096 * 4096 = 4096)
    (plain : permits initial.kernel (fun access => access.mapped && !access.executable)
      (initial.registers .rdi) 4096 = true) :
    let base := initial.registers .rdi
    Internal.Reaches initial .all (fun final =>
      (∃ rcx r11,
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          kernel := initial.kernel.setAccess base 4096 access
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.SameExcept.all code
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, protection, aligned, sized, plain, next, BitVec.reduceBEq, Nat.reduceBNe,
    Nat.reduceBEq, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, by simp [zero]⟩
  by_cases failed : syscallError choice.returned = true
  · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [zero, failed]⟩
  · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff4#64, by decide, by simp [zero, failed]⟩

theorem Contract.sysMunmap (address : BitVec 64) (size : Nat) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 11#64)
    (aligned : (initial.registers .rdi).toNat % 4096 = 0)
    (sized : ((initial.registers .rsi).toNat + 4095) / 4096 * 4096 = size)
    (nonempty : 0 < size)
    (below : (initial.registers .rdi).toNat + size ≤ 2^63)
    (plain : permits initial.kernel (fun access => !access.executable) (initial.registers .rdi) size = true) :
    let base := initial.registers .rdi
    Internal.Reaches initial .all (fun final =>
      (∃ rcx r11,
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          kernel := initial.kernel.setAccess base size .unmapped
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.SameExcept.all code
  intro choice
  rw [one fetched location choice]
  have empty : (size == 0) = false := by simp; omega
  have wraps : decide ((initial.registers .rdi).toNat + size > 2^63) = false := by simp; omega
  simp only [stepOp, number, aligned, sized, plain, empty, wraps, next, BitVec.reduceBEq, Nat.reduceBNe,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, by simp [zero]⟩
  by_cases failed : syscallError choice.returned = true
  · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [zero, failed]⟩
  · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff4#64, by decide, by simp [zero, failed]⟩

theorem Contract.sysBrk (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 12#64) :
    let target := initial.registers .rdi
    let current := initial.kernel.programBreak
    let oldPage := (current.toNat + 4095) / 4096 * 4096
    let newPage := (target.toNat + 4095) / 4096 * 4096
    Internal.Reaches initial .all (fun final =>
      (∃ rcx r11 base size access,
        (initial.kernel.breakStart ≤ target ∧ newPage ≤ 2^63 ∧
          ((oldPage ≤ newPage ∧ base = BitVec.ofNat 64 oldPage ∧ size = newPage - oldPage ∧ access = .readWrite ∧
              ∃ region : Region, region.Has base size ∧ region.length = size ∧ initial.kernel.Unmapped region) ∨
            (newPage < oldPage ∧ oldPage ≤ 2^63 ∧ base = BitVec.ofNat 64 newPage ∧ size = oldPage - newPage ∧
              access = .unmapped))) ∧
        final = { ((initial.writeRegister .rax target).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes base size (fun _ => 0)
          kernel := (initial.kernel.setBreak target).setAccess base size access
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11,
        final = { ((initial.writeRegister .rax current).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.SameExcept.all code
  intro choice
  rw [one fetched location choice]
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

theorem Contract.sysArchPrctl (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 158#64)
    (code : initial.registers .rdi = 0x1002#64)
    (user : initial.registers .rsi < 0x7ffffffff000#64) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11, .fsBase] } (fun final =>
      ∃ rcx r11,
        final = { (((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11).writeRegister .fsBase
            (initial.registers .rsi) with
          status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by
    rintro _ ⟨_, _, rfl⟩ kept
    exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, kept⟩)
  intro choice
  rw [one fetched location choice]
  exact ⟨choice.rcx, choice.r11, by simp [stepOp, number, code, user, next, MachineState.writeRegister]⟩

theorem Contract.sysSetTidAddress (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 218#64) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11] } (fun final =>
      ∃ rcx r11,
        final = { ((initial.writeRegister .rax initial.kernel.tid).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by
    rintro _ ⟨_, _, rfl⟩ kept
    exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, kept⟩)
  intro choice
  rw [one fetched location choice]
  exact ⟨choice.rcx, choice.r11, by simp [stepOp, number, next]⟩

theorem Contract.sysIoctl (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 16#64)
    (request : (initial.registers .rsi).setWidth 32 = 0x5413#32)
    (writable : permits initial.kernel Access.writable (initial.registers .rdx) 8 = true) :
    let buffer := initial.registers .rdx
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], memory := [Internal.Region.written buffer 8] } (fun final =>
      (∃ rcx r11 bytes, (initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = true ∧
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes buffer 8 bytes
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          ((initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, request, writable, next, BitVec.reduceBEq, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  by_cases access : (initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, choice.bytes, trivial, by simp [zero]⟩
  by_cases failed : syscallError choice.returned = true
  · exact .inr ⟨choice.rcx, choice.r11, choice.returned, by simpa [access] using failed, by simp [zero, failed]⟩
  · exact .inr ⟨choice.rcx, choice.r11, 0xffffffffffffffe7#64, by simp <;> decide, by simp [zero, failed]⟩

theorem Contract.sysWritev (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState) (world : World)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 20#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor)
    (count : (initial.registers .rdx).toNat ≤ 1024)
    (table : permits initial.kernel Access.readable (initial.registers .rsi)
      (16 * (initial.registers .rdx).toNat) = true)
    (buffers : ((iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat).all fun slice =>
      permits initial.kernel Access.readable slice.1 slice.2) = true)
    (ready : initial.files.writeReady descriptor
      ((iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat).map Prod.snd).sum = true) :
    let slices := iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat
    let total := (slices.map Prod.snd).sum
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        (initial.files.writable descriptor = true ∧ returned.toNat ≤ total ∧ returned ≤ 0x7ffff000#64 ∧
          (total = 0 ∨ returned ≠ 0#64) ∧ (initial.files.isPipe descriptor = true → returned.toNat = total)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := initial.files.put descriptor (readSlices initial.memory slices returned.toNat)
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (initial.files.writable descriptor = true → world.writeError initial.files descriptor returned) ∧
          ((initial.files.descriptors descriptor).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) world := by
  apply Block.of_stepIn (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice allowed
  specialize allowed address length location fetched (.inr number)
  rw [one fetched location choice] at allowed ⊢
  subst file
  have small : decide ((initial.registers .rdx).toNat ≤ 1024) = true := decide_eq_true count
  simp only [stepOp, number, ready, Bool.not_true, small, table, buffers, next, BitVec.reduceBEq, Bool.false_eq_true,
    Bool.and_self, ↓reduceIte] at allowed ⊢
  by_cases access : (initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = true
  case neg =>
    have missing : initial.files.descriptors ((initial.registers .rdi).setWidth 32) = none := by simpa using access
    exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64,
      by simp [syscallError, FileSystem.writable, missing] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at allowed ⊢
  generalize iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat = slices at allowed ⊢
  generalize (slices.map Prod.snd).sum = total at allowed ⊢
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simp only [writeCount, Bool.and_eq_true, decide_eq_true_eq] at ok
    simpa [and_assoc] using ok
  · next no =>
    simp only [ite_eq_right no] at allowed
    let returned := if syscallError choice.returned then choice.returned else 0xfffffffffffffffb#64
    have failed : syscallError returned = true := by unfold returned; split <;> first | assumption | decide
    exact .inr ⟨choice.rcx, choice.r11, returned, ⟨failed, allowed (by simp) failed, by simp⟩, rfl⟩

theorem Contract.mov (address : BitVec 64) (destination source : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.mov destination source))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validMove destination source = true)
    (readable : initial.canRead source = true)
    (writable : initial.canWrite destination = true) :
    Internal.Reaches initial (destination.changes initial) (· = { initial.writeOperand width destination (initial.readOperand width source) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next, valid, readable, writable, MachineState.readOperand, MachineState.writeOperand,
    MachineState.writeOperand64_setWidth initial destination _ hasWidth]

private theorem storeSlices_outside (memory : Memory) (bytes : List (Fin 256))
    (slices : List (BitVec 64 × Nat)) (other : BitVec 64)
    (away : ∀ slice ∈ slices, other.toNat < slice.1.toNat ∨ slice.1.toNat + slice.2 ≤ other.toNat) :
    storeSlices memory bytes slices other = memory other := by
  induction slices generalizing memory bytes with
  | nil => rfl
  | cons slice rest ih =>
    rw [storeSlices, ih _ _ fun slice inside => away slice (List.mem_cons_of_mem _ inside)]
    have := away slice List.mem_cons_self
    simp only [Memory.storeBytes]
    split <;> first | omega | rfl

theorem Contract.sysReadv (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 19#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor)
    (count : (initial.registers .rdx).toNat ≤ 1024)
    (table : permits initial.kernel Access.readable (initial.registers .rsi)
      (16 * (initial.registers .rdx).toNat) = true)
    (buffers : ((iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat).all fun slice =>
      permits initial.kernel Access.writable slice.1 slice.2) = true)
    (ready : initial.files.readReady descriptor
      ((iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat).map Prod.snd).sum = true) :
    let slices := iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat
    let total := (slices.map Prod.snd).sum
    let unread := initial.files.unread descriptor
    Internal.Reaches initial { registers := [.rax, .rcx, .r11]
                               memory := slices.map fun slice => Internal.Region.written slice.1 slice.2
                               files := true } (fun final =>
      (∃ rcx r11 returned,
        (initial.files.readable descriptor = true ∧ returned.toNat ≤ total ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
          (total = 0 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := storeSlices initial.memory (unread.take returned.toNat) slices
          files := initial.files.consume descriptor returned.toNat
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          ((initial.files.descriptors descriptor).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
          fun _ address _ away =>
            storeSlices_outside _ _ _ _ fun slice inside => by
              have := outside_written (away _ (List.mem_map_of_mem inside))
              omega,
          fun _ _ _ => rfl, fun _ _ => rfl, fun _ out => by simp at out, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  subst file
  have small : decide ((initial.registers .rdx).toNat ≤ 1024) = true := decide_eq_true count
  simp only [stepOp, number, ready, Bool.not_true, small, table, buffers, next, BitVec.reduceBEq, Bool.false_eq_true,
    Bool.and_self, ↓reduceIte]
  by_cases access : (initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize iovecs initial.memory (initial.registers .rsi) (initial.registers .rdx).toNat = slices
  generalize (slices.map Prod.snd).sum = total
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simpa [readCount, and_assoc, or_assoc] using ok
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned,
        by simpa [access] using failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by simp <;> decide, rfl⟩

theorem Contract.sysLseek (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 8#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor)
    (whence : (initial.registers .rdx).setWidth 32 ≤ 2#32) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 position,
        initial.files.seek descriptor (initial.registers .rsi).toInt ((initial.registers .rdx).setWidth 32) =
          some position ∧
        final = { ((initial.writeRegister .rax (BitVec.ofNat 64 position)).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := initial.files.setPosition descriptor position
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          ((initial.files.descriptors descriptor).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  subst file
  simp only [stepOp, number, whence, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases access : (initial.files.descriptors ((initial.registers .rdi).setWidth 32)).isSome = true
  case neg => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [access] <;> decide, by simp [access]⟩
  simp only [access, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  next position sought =>
    by_cases returned : choice.returned = BitVec.ofNat 64 position
    · exact .inl ⟨choice.rcx, choice.r11, position, sought, by simp [returned]⟩
    by_cases failed : syscallError choice.returned = true
    · exact .inr ⟨choice.rcx, choice.r11, choice.returned, by simpa [access] using failed, by simp [returned, failed]⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by simp <;> decide, by simp [returned, failed]⟩
  next =>
    by_cases failed : syscallError choice.returned = true
    · exact .inr ⟨choice.rcx, choice.r11, choice.returned, by simpa [access] using failed, by simp [failed]⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xffffffffffffffe3#64, by simp <;> decide, by simp [failed]⟩

theorem Contract.sysSchedGetaffinity (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 204#64)
    (thread : initial.registers .rdi = 0#64)
    (writable : permits initial.kernel Access.writable (initial.registers .rdx) (initial.registers .rsi).toNat = true) :
    let mask := initial.registers .rdx
    let size := (initial.registers .rsi).toNat
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], memory := [Internal.Region.written mask size] } (fun final =>
      (∃ (rcx r11 : BitVec 64) (written : List (Fin 256)), (written.length ≤ size ∧ ∃ byte ∈ written, byte ≠ 0) ∧
        final = { ((initial.writeRegister .rax (BitVec.ofNat 64 written.length)).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes mask size (bytesAt written mask initial.memory)
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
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
  by_cases failed : syscallError choice.returned = true
  · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [failed]⟩
  · exact .inr ⟨choice.rcx, choice.r11, 0xffffffffffffffea#64, by decide, by simp [failed]⟩

theorem Contract.sysClose (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 3#64)
    (named : (initial.registers .rdi).setWidth 32 = descriptor) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11, (initial.files.descriptors descriptor).isSome = true ∧
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := initial.files.close descriptor
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (returned = 0xfffffffffffffff7#64 ↔ initial.files.descriptors descriptor = none)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := initial.files.close descriptor
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> exact fun code =>
      ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, named, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  cases h : initial.files.descriptors descriptor with
  | none => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by decide, rfl⟩
  | some d =>
    by_cases zero : choice.returned = 0#64
    · exact .inl ⟨choice.rcx, choice.r11, rfl, by simp [zero]⟩
    by_cases failed : (syscallError choice.returned && choice.returned != 0xfffffffffffffff7#64) = true
    · exact .inr ⟨choice.rcx, choice.r11, choice.returned,
        by simpa using failed, by simp only [failed, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, Bool.or_true]⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by simp <;> decide,
        by simp [zero, Bool.eq_false_iff.mpr failed]⟩

theorem Contract.sysOpen (address : BitVec 64) (path : Path) (flags : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 2#64)
    (named : readPath initial.memory (initial.registers .rdi) = path)
    (mode : (initial.registers .rsi).setWidth 32 = flags)
    (supported : flags = 0#32 ∨ flags = 0x8000#32 ∨ openForOutput flags = true)
    (readable : permits initial.kernel Access.readable (initial.registers .rdi) (min (path.length + 1) 4096) = true) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned id,
        (initial.files.openId path (openForOutput flags) = some id ∧
          path ≠ [] ∧ path.length < 4096 ∧
          returned < 0x80000000#64 ∧
          initial.files.descriptors (returned.setWidth 32) = none ∧
          ∀ i < (returned.setWidth 32).toNat, initial.files.descriptors (BitVec.ofNat 32 i) ≠ none) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := if openForOutput flags then initial.files.openOutput (returned.setWidth 32) path
            else initial.files.openFile (returned.setWidth 32) path
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, named, mode, supported, readable, next, BitVec.reduceBEq, Bool.false_eq_true,
    and_self, ↓reduceIte]
  split
  case' h_2 id found =>
    split
    next ok => exact .inl ⟨choice.rcx, choice.r11, choice.returned, id, ⟨found, ok⟩, rfl⟩
  all_goals
    by_cases failed : syscallError choice.returned = true
    · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [failed]⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffe#64, by decide, by simp [failed]⟩

theorem Contract.sysPipe (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 22#64)
    (writable : permits initial.kernel Access.writable (initial.registers .rdi) 8 = true) :
    let buffer := initial.registers .rdi
    Internal.Reaches initial { registers := [.rax, .rcx, .r11]
                               memory := [Internal.Region.written buffer 8]
                               files := true } (fun final =>
      (∃ (rcx r11 : BitVec 64) (reader writer : BitVec 32),
        (reader < 0x80000000#32 ∧ writer < 0x80000000#32 ∧ reader ≠ writer ∧
          initial.files.descriptors reader = none ∧ initial.files.descriptors writer = none) ∧
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes buffer 8 (littleEndianAt (writer ++ reader) buffer)
          files := initial.files.newPipe reader writer
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory, fun _ _ _ => rfl, fun _ _ => rfl, fun _ out => by simp at out, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, _, _, ?_, rfl⟩
    simp [and_assoc] at ok
    exact ok.2
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by decide, rfl⟩

theorem Contract.sysFstat (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 5#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor)
    (writable : permits initial.kernel Access.writable (initial.registers .rsi) 144 = true) :
    let buffer := initial.registers .rsi
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], memory := [Internal.Region.written buffer 144] } (fun final =>
      (∃ rcx r11 bytes, initial.files.matchesStat descriptor buffer bytes = true ∧
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes buffer 144 bytes
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (returned = 0xfffffffffffffff7#64 ↔ initial.files.descriptors descriptor = none)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, file, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next closed => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [closed] <;> decide, rfl⟩
  rename_i present
  simp only [present, iff_false]
  split
  · next ok => exact .inl ⟨choice.rcx, choice.r11, choice.bytes, (Bool.and_eq_true _ _ |>.mp ok).2, rfl⟩
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned,
        by simpa using failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by decide, rfl⟩

theorem Contract.sysFcntl (address : BitVec 64) (descriptor command : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 72#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor)
    (operation : (initial.registers .rsi).setWidth 32 = command)
    (supported : command = 1#32 ∨ command = 3#32 ∨ command = 1031#32 ∨ command = 1032#32) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11] } (fun final =>
      (∃ rcx r11 result,
        initial.files.matchesFcntl descriptor command ((initial.registers .rdx).setWidth 32) result = true ∧
        final = { ((initial.writeRegister .rax result).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (initial.files.descriptors descriptor = none → returned = 0xfffffffffffffff7#64) ∧
          (returned = 0xfffffffffffffff7#64 → initial.files.descriptors descriptor = none ∨
            command = 1031#32 ∨ command = 1032#32)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> exact fun code =>
      ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, file, operation, supported, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next closed => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [closed] <;> decide, rfl⟩
  rename_i present
  simp only [present, false_implies, true_and, false_or]
  split
  · next ok => exact .inl ⟨choice.rcx, choice.r11, choice.returned, ok, rfl⟩
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned,
        by simpa only [Bool.and_eq_true, decide_eq_true_eq] using failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by simp <;> decide, rfl⟩

theorem Contract.sysSplice (address : BitVec 64) (source target : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 275#64)
    (input : (initial.registers .rdi).setWidth 32 = source)
    (output : (initial.registers .rdx).setWidth 32 = target)
    (mode : initial.registers .rsi = 0#64 ∧ initial.registers .r10 = 0#64 ∧
      (initial.registers .r9).setWidth 32 = 0#32)
    (pipe : ((initial.registers .r8).toNat == 0 || initial.files.isPipe source || initial.files.isPipe target) = true)
    (readable : initial.files.readReady source (initial.registers .r8).toNat = true)
    (writable : initial.files.writeReady target (initial.registers .r8).toNat (splice := true) = true) :
    let count := initial.registers .r8
    let unread := initial.files.unread source
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        ((count = 0#64 ∨ initial.files.readable source = true ∧ initial.files.writable target = true) ∧
          returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
          (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := (initial.files.consume source returned.toNat).put target (unread.take returned.toNat)
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, input, output, mode, pipe, readable, writable, true_and, next,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simpa [readCount, and_assoc, or_assoc, BitVec.le_def, ← BitVec.toNat_inj] using ok
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by decide, rfl⟩

theorem Contract.sysCopyFileRange (address : BitVec 64) (source target : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 326#64)
    (input : (initial.registers .rdi).setWidth 32 = source)
    (output : (initial.registers .rdx).setWidth 32 = target)
    (mode : initial.registers .rsi = 0#64 ∧ initial.registers .r10 = 0#64 ∧
      (initial.registers .r9).setWidth 32 = 0#32)
    (files : initial.files.distinctRegular source target = true) :
    let count := initial.registers .r8
    let unread := initial.files.unread source
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        (initial.files.readable source = true ∧ initial.files.writable target = true ∧
          returned ≤ count ∧ returned ≤ 0x7fffffffffffffff#64 ∧ returned.toNat ≤ unread.length ∧
          (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := (initial.files.consume source returned.toNat).put target (unread.take returned.toNat)
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, input, output, mode, files, true_and, next,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next ok =>
    refine .inl ⟨choice.rcx, choice.r11, choice.returned, ?_, rfl⟩
    simpa [readCount, and_assoc, or_assoc, BitVec.le_def, ← BitVec.toNat_inj] using ok
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffffb#64, by decide, rfl⟩

theorem Contract.sysFadvise64 (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 221#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor) :
    Internal.Reaches initial { registers := [.rax, .rcx, .r11] } (fun final =>
      (∃ rcx r11, (initial.files.descriptors descriptor ≠ none ∧ 0 ≤ (initial.registers .rdx).toInt ∧
          (initial.registers .r10).setWidth 32 ≤ 5#32) ∧
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (returned = 0xfffffffffffffff7#64 ↔ initial.files.descriptors descriptor = none)) ∧
        final = { ((initial.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> exact fun code =>
      ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, file, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  split
  · next closed => exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff7#64, by simp [closed] <;> decide, rfl⟩
  rename_i present
  simp only [present, iff_false]
  split
  · next ok => exact .inl ⟨choice.rcx, choice.r11, ⟨present, ok.2⟩, rfl⟩
  · split
    · next failed => exact .inr ⟨choice.rcx, choice.r11, choice.returned,
        by simpa using failed, rfl⟩
    · exact .inr ⟨choice.rcx, choice.r11, 0xffffffffffffffea#64, by decide, rfl⟩

theorem Contract.sysClockGettime (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 228#64)
    (clock : (initial.registers .rdi).setWidth 32 ≤ 7#32)
    (writable : permits initial.kernel Access.writable (initial.registers .rsi) 16 = true) :
    let time := initial.registers .rsi
    Internal.Reaches initial { registers := [.rax, .rcx, .r11], memory := [Internal.Region.written time 16] } (fun final =>
      ∃ rcx r11 bytes, (readLittleEndian bytes (time + 8#64) 8).toNat < 1000000000 ∧
        final = { ((initial.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := initial.memory.storeBytes time 16 bytes
          status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by
    rintro _ ⟨_, _, _, _, rfl⟩
    exact fun code => ⟨fun _ _ out => by simp_all [MachineState.writeRegister], fun _ _ _ => rfl,
      (store_except initial _ _ _ code).sameMemory, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, clock, writable, next, BitVec.reduceBEq, Bool.false_eq_true, decide_true,
    Bool.and_self, ↓reduceIte]
  by_cases small : (readLittleEndian choice.bytes (initial.registers .rsi + 8#64) 8).toNat < 1000000000
  · exact ⟨choice.rcx, choice.r11, choice.bytes, small, by simp [small]⟩
  · exact ⟨choice.rcx, choice.r11, fun _ => 0, by simp [readLittleEndian, List.range_succ], by simp [small]⟩

end Rivet
