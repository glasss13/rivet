module
public import Rivet.Laws.Block
public import Rivet.Laws.Operands
public import Rivet.Laws.Regions
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Memory
import all Rivet.Laws.Block
-- Instruction contracts: one `Block` per modeled operation, proved against `step`. The contract for
-- `Op.x` is `Contract.x`; for `Op.binary .y`, it is `Contract.y`; for `Op.syscall`, it is the system
-- call's, `Contract.sysExitGroup`, `Contract.sysWrite`, `Contract.sysRead`, `Contract.sysMmap`,
-- `Contract.sysMprotect`, `Contract.sysMunmap`, `Contract.sysArchPrctl`, `Contract.sysSetTidAddress`,
-- `Contract.sysIoctl` or `Contract.sysWritev`.
@[expose] public section
namespace Rivet

private theorem MachineState.writeOperand64_flags (state : MachineState) (operand : Operand)
    (value : BitVec 64) :
    (state.writeOperand64 operand value).carryFlag = state.carryFlag ∧
      (state.writeOperand64 operand value).zeroFlag = state.zeroFlag ∧
      (state.writeOperand64 operand value).signFlag = state.signFlag ∧
      (state.writeOperand64 operand value).overflowFlag = state.overflowFlag := by
  cases operand <;> simp [MachineState.writeOperand64, MachineState.write, MachineState.writeMemory]

-- A store of the instruction's width keeps only that many low bytes of the value.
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
      simp only [BitVec.toNat_setWidth, bits]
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

private theorem except_congr {t u s : MachineState} {c : Changes} (same : u.ExceptCode s c)
    (registers : t.registers = u.registers := by rfl) (xmm : t.xmmRegisters = u.xmmRegisters := by rfl)
    (memory : t.memory = u.memory := by rfl) (kernel : t.kernel = u.kernel := by rfl)
    (files : t.files = u.files := by rfl) :
    t.ExceptCode s c := fun code =>
  have same := same (by unfold MachineState.code at *; rwa [← memory, ← kernel])
  ⟨fun h register out => registers ▸ same.sameRegisters h register out,
    fun h register out => xmm ▸ same.sameXmm h register out,
    fun h address size away fits => memory ▸ same.sameMemory h address size away fits,
    fun h out => kernel ▸ same.sameKernel h out, fun h out => files ▸ same.sameFiles h out, code⟩

private theorem write_except (state : MachineState) (register : Reg) (value : BitVec 64) :
    (state.write register value).ExceptCode state { registers := [register] } := fun code =>
  ⟨fun _ other out => by simp_all [MachineState.write], fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem write_write_except (state : MachineState) (first second : Reg) (one two : BitVec 64) :
    ((state.write first one).write second two).ExceptCode state { registers := [first, second] } := fun code =>
  ⟨fun _ other out => by simp_all [MachineState.write], fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem store_except (state : MachineState) (base : BitVec 64) (length : Nat) (bytes : Memory) :
    ({ state with memory := state.memory.storeBytes base length bytes } : MachineState).ExceptCode state
      { memory := [(base.toNat, base.toNat + length)] } := fun code =>
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ address size away fits => Internal.readBytes_congr (fits := fits) fun other low high => by
    have := away _ List.mem_cons_self
    simp only [Memory.storeBytes]
    split <;> first | omega | rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem writeXmm_except (state : MachineState) (destination : Xmm) (value : BitVec 128) :
    ({ state with xmmRegisters := fun register =>
        if register = destination then value else state.xmmRegisters register } : MachineState).ExceptCode state
      { xmm := [destination] } := fun code =>
  ⟨fun _ _ _ => rfl, fun _ other out => by simp_all, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem push_except (state : MachineState) (value : BitVec 64) :
    ((state.writeMemory (state.registers .rsp - 8#64) .qword value).write .rsp
      (state.registers .rsp - 8#64)).ExceptCode state
      { registers := [.rsp], memory := [((state.registers .rsp - 8#64).toNat,
        (state.registers .rsp - 8#64).toNat + 8)] } := fun code =>
  ⟨fun _ other out => by simp_all [MachineState.write, MachineState.writeMemory], fun _ _ _ => rfl,
    fun _ address size away fits => Internal.readBytes_congr (fits := fits) fun other low high => by
    have := away _ List.mem_cons_self
    simp only [MachineState.write, MachineState.writeMemory, Memory.storeBytes, Width.bytes]
    split <;> first | omega | rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩

private theorem writeOperand_except (state : MachineState) (width : Width) (destination : Operand)
    (value : BitVec width.bits) :
    (state.writeOperand width destination value).ExceptCode state (destination.changes state) := by
  unfold MachineState.writeOperand MachineState.writeOperand64
  cases destination with
  | reg8 register | reg16 register | reg32 register | reg64 register => exact write_except _ _ _
  | memory width address => exact store_except _ _ _ _
  | immediate => exact fun _ => Internal.MachineState.Except.refl

theorem Contract.movd (address : BitVec 64) (destination : Xmm) (source : Reg32)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.movd destination source)) :
    let value := ((initial.registers source.parent).setWidth 32).setWidth 128
    Block initial { xmm := [destination] } (· = { initial with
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
    Block initial { xmm := [destination] } (· = { initial with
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
    let value := readBytes initial.memory pointer 16
    Block initial { xmm := [destination] } (· = { initial with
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
    Block initial { memory := [(pointer.toNat, pointer.toNat + 16)] } (· = { initial with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination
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
    Block initial { registers := [destination.parent] } (· = { initial.write destination.parent ((initial.readOperand width source).setWidth 64) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_except _ _ _))
  intro choice
  rw [one fetched location choice]
  have encoded : (source.width == some .byte || source.width == some .word) = true := by
    rcases valid with rfl | rfl <;> simp [hasWidth]
  have extended : ((initial.readOperand64 source).setWidth width.bits).setWidth 64 = initial.readOperand64 source := by
    rcases valid with rfl | rfl <;> cases source <;> simp_all [MachineState.readOperand64]
  simp [stepOp, encoded, readable, next, MachineState.write, MachineState.readOperand, extended]

private theorem signExtend_eq_add (value : BitVec 32) :
    value.signExtend 64 = value.setWidth 64 + if value < 0x80000000#32 then 0#64 else 0xFFFFFFFF00000000#64 := by
  apply BitVec.eq_of_toNat_eq
  have small := value.isLt
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_add]
  simp only [BitVec.lt_def]
  split <;> split <;> simp_all <;> omega

theorem Contract.movsxd (address : BitVec 64) (destination : Reg) (source : Operand)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.movsxd destination source))
    (valid : source.width = some .dword)
    (readable : initial.canRead source = true) :
    let value := initial.readOperand .dword source
    Block initial { registers := [destination] } (· = { initial.write destination
        (value.setWidth 64 + if value < 0x80000000#32 then 0#64 else 0xFFFFFFFF00000000#64) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  intro value
  rw [← signExtend_eq_add]
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_except _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, valid, readable, next, MachineState.write, MachineState.readOperand, value]

-- Interpreter plumbing is shared privately; public rules expose opcode semantics.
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
    Block initial (if operation.writes then destination.changes initial else {}) (· = { updated with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := operation.carry left right result initial.carryFlag,
      overflowFlag := operation.overflow left right result initial.carryFlag, signFlag := result.msb }) := by
  apply Block.of_step (by rintro _ rfl; by_cases writes : operation.writes = true <;> simp only [writes, ↓reduceIte] <;>
    first | exact except_congr (writeOperand_except _ _ _ _) | exact except_congr fun _ => Internal.MachineState.Except.refl)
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
      status := .running (address + BitVec.ofNat 64 length), zeroFlag := result == 0#width.bits,
      carryFlag := result < left, overflowFlag := left.saddOverflow right,
      signFlag := result.msb }) := by
  exact binary .add address destination source initial width location fetched hasWidth valid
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial {} (· = { initial with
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
    Block initial {} (· = { initial with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial (destination.changes initial) (fun final => ∃ sign zero : Bool,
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

theorem Contract.mul (address : BitVec 64) (source : Reg) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.mul source)) :
    let product := (initial.registers .rax).setWidth 128 * (initial.registers source).setWidth 128
    let high := (product >>> 64).setWidth 64
    Block initial { registers := [.rax, .rdx] } (fun final => ∃ sign zero : Bool,
      final = { (initial.write .rax (initial.registers .rax * initial.registers source)).write .rdx high with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := high != 0#64, overflowFlag := high != 0#64, signFlag := sign, zeroFlag := zero }) := by
  apply Block.of_step (by rintro _ ⟨_, _, rfl⟩; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  refine ⟨choice.signFlag, choice.zeroFlag, ?_⟩
  rw [one fetched location choice]
  simp [stepOp, next, MachineState.write]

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
    Block initial (destination.changes initial) (fun final => ∃ sign overflow : Bool,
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

theorem Contract.shift (address : BitVec 64) (operation : ShiftOp)
    (destination : Operand) (count : Nat) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.shift operation destination count))
    (width : Width := match destination.width with
      | some width => width
      | none => .qword)
    (hasWidth : destination.width = some width)
    (valid : validShift destination count = true) :
    let amount := count % width.bits
    let value := initial.readOperand width destination
    let result : BitVec width.bits := match operation with
      | .shl => value <<< amount
      | .shr => value >>> amount
      | .sar => value.sshiftRight amount
    Block initial (destination.changes initial) (fun final => ∃ overflow : Bool,
      final = { initial.writeOperand width destination result with
        status := .running (address + BitVec.ofNat 64 length)
        carryFlag := if amount = 0 then initial.carryFlag else
          value.getLsbD (match operation with | .shl => width.bits - amount | .shr | .sar => amount - 1)
        zeroFlag := if amount = 0 then initial.zeroFlag else result == 0#width.bits
        signFlag := if amount = 0 then initial.signFlag else result.msb
        overflowFlag := if amount = 0 then initial.overflowFlag else if amount = 1 then
            (match operation with | .shl => result.msb != value.msb | .shr => value.msb | .sar => false)
          else overflow }) := by
  apply Block.of_step (by rintro _ ⟨_, rfl⟩; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  refine ⟨choice.overflowFlag, ?_⟩
  rw [one fetched location choice]
  simp only [stepOp, valid, ite_true]
  rw [hasWidth]
  simp only [Option.getD_some, MachineState.readOperand, MachineState.writeOperand]
  cases operation <;> split <;>
    simp only [toNat_beq_zero] <;> simp_all [next, MachineState.writeOperand64_flags]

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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination (-initial.readOperand width destination - 1#width.bits) with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand .byte destination (if condition.holds initial then 1#8 else 0#8) with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination value with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination result with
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
    Block initial {} (· = { initial with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.Except.refl)
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next]

theorem Contract.jmp (address : BitVec 64) (target : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.jmp target))
    (valid : target.width.getD .qword = .qword)
    (readable : initial.canRead target = true) :
    Block initial {} (· = { initial with status := .running (initial.readOperand .qword target) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.Except.refl)
  intro choice
  rw [one fetched location choice]
  simp [stepOp, valid, readable, MachineState.readOperand]

theorem Contract.jcc (address : BitVec 64) (condition : Condition) (target : BitVec 64)
    (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.jcc condition target)) :
    Block initial {} (· = { initial with
      status := .running (if condition.holds initial then target else (address + BitVec.ofNat 64 length)) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.Except.refl)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, next]
  split <;> rfl

theorem Contract.push (address : BitVec 64) (source : Reg) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.push source))
    (writable : permits initial.kernel Access.writable (initial.registers .rsp - 8#64) 8 = true) :
    Block initial { registers := [.rsp], memory := [((initial.registers .rsp - 8#64).toNat,
      (initial.registers .rsp - 8#64).toNat + 8)] } (· = {
      (initial.writeMemory (initial.registers .rsp - 8#64) .qword (initial.registers source)).write
        .rsp (initial.registers .rsp - 8#64) with status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (push_except _ _))
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, writable, ite_true]
  simp [next, MachineState.write, MachineState.writeMemory]

theorem Contract.pop (address : BitVec 64) (destination : Reg) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.pop destination))
    (readable : permits initial.kernel Access.readable (initial.registers .rsp) 8 = true) :
    Block initial { registers := [.rsp, destination] } (· = {
      (initial.write .rsp (initial.registers .rsp + 8#64)).write destination
        (readBytes initial.memory (initial.registers .rsp) 8) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_write_except _ _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, readable, next, MachineState.write]

theorem Contract.call (address : BitVec 64) (target : Operand) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length (.call target))
    (valid : target.width.getD .qword = .qword)
    (readable : initial.canRead target = true)
    (writable : permits initial.kernel Access.writable (initial.registers .rsp - 8#64) 8 = true) :
    Block initial { registers := [.rsp], memory := [((initial.registers .rsp - 8#64).toNat,
      (initial.registers .rsp - 8#64).toNat + 8)] } (· = {
      (initial.writeMemory (initial.registers .rsp - 8#64) .qword
        (address + BitVec.ofNat 64 length)).write .rsp (initial.registers .rsp - 8#64) with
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
    Block initial { registers := [.rsp] } (· = { initial.write .rsp (initial.registers .rsp + 8#64) with
      status := .running (readBytes initial.memory (initial.registers .rsp) 8) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (write_except _ _ _))
  intro choice
  rw [one fetched location choice]
  simp_all [MachineState.write, stepOp]

theorem Contract.sysExitGroup (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 231#64) :
    Block initial {} (· = { initial with
      status := .exited ((initial.registers .rdi).setWidth 8) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr fun _ => Internal.MachineState.Except.refl)
  intro choice
  rw [one fetched location choice]
  simp [stepOp, number]

-- Linux writes some of the bytes, at most `count`, or none and returns an error. The descriptor is
-- the low 32 bits of `rdi`.
theorem Contract.sysWrite (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 1#64)
    (named : (initial.registers .rdi).setWidth 32 = descriptor)
    (readable : permits initial.kernel Access.readable (initial.registers .rsi) (initial.registers .rdx).toNat = true) :
    let buffer := initial.registers .rsi
    let count := initial.registers .rdx
    Block initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        (returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧ (count = 0#64 ∨ returned ≠ 0#64)) ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          files := fun other =>
            if other = descriptor then
              { initial.files descriptor with
                written := (initial.files descriptor).written ++ readSlice initial.memory buffer returned.toNat }
            else initial.files other
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  subst named
  simp only [stepOp, number, readable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  have allowed : writeReturns (initial.registers .rdx).toNat
      (if writeReturns (initial.registers .rdx).toNat choice.returned = true then choice.returned
        else 0xfffffffffffffffb#64) = true := by
    split <;> simp_all [writeReturns]
  generalize (if writeReturns (initial.registers .rdx).toNat choice.returned = true then choice.returned
    else 0xfffffffffffffffb#64) = returned at allowed ⊢
  by_cases failed : 0xfffffffffffff001#64 ≤ returned
  · refine .inr ⟨choice.rcx, choice.r11, returned, failed, ?_⟩
    simp only [failed, ite_true, readSlice, List.range_zero, List.map_nil, List.append_nil, MachineState.write]
    congr 1
    funext other
    split <;> simp_all
  · refine .inl ⟨choice.rcx, choice.r11, returned, ?_, by simp [failed]⟩
    simp_all [writeReturns, BitVec.le_def, ← BitVec.toNat_inj]

theorem Contract.sysRead (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 0#64)
    (named : (initial.registers .rdi).setWidth 32 = descriptor)
    (writable : permits initial.kernel Access.writable (initial.registers .rsi) (initial.registers .rdx).toNat = true) :
    let buffer := initial.registers .rsi
    let count := initial.registers .rdx
    let unread := (initial.files descriptor).unread
    Block initial { registers := [.rax, .rcx, .r11]
                    memory := [(buffer.toNat, buffer.toNat + count.toNat)]
                    files := true } (fun final =>
      (∃ rcx r11 returned,
        (returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧ returned.toNat ≤ unread.length ∧
          (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          memory := initial.memory.storeBytes buffer count.toNat
            (bytesAt (unread.take returned.toNat) buffer initial.memory)
          files := fun other =>
            if other = descriptor then { initial.files descriptor with unread := unread.drop returned.toNat }
            else initial.files other
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory,
          fun _ _ => rfl, fun _ out => by simp at out, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  subst named
  simp only [stepOp, number, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  have arrayBytes (l : List (Fin 256)) :
      Internal.arrayAt l.toArray (initial.registers .rsi) initial.memory =
        bytesAt l (initial.registers .rsi) initial.memory := by
    funext address; simp [Internal.arrayAt, bytesAt]
  simp only [arrayBytes]
  have allowed : readReturns (initial.files ((initial.registers .rdi).setWidth 32)).unread.length
      (initial.registers .rdx)
      (if readReturns (initial.files ((initial.registers .rdi).setWidth 32)).unread.length
          (initial.registers .rdx) choice.returned = true then choice.returned
        else 0xfffffffffffffffb#64) = true := by
    split <;> simp_all [readReturns]
  generalize (if readReturns (initial.files ((initial.registers .rdi).setWidth 32)).unread.length
      (initial.registers .rdx) choice.returned = true then choice.returned
    else 0xfffffffffffffffb#64) = returned at allowed ⊢
  by_cases failed : 0xfffffffffffff001#64 ≤ returned
  · refine .inr ⟨choice.rcx, choice.r11, returned, failed, ?_⟩
    have kept : initial.memory.storeBytes (initial.registers .rsi) (initial.registers .rdx).toNat
        (bytesAt [] (initial.registers .rsi) initial.memory) = initial.memory := by
      funext other
      simp [Memory.storeBytes, bytesAt]
    simp only [failed, ite_true, List.take_zero, List.drop_zero, kept, MachineState.write]
    congr 1
    funext other
    split <;> simp_all
  · refine .inl ⟨choice.rcx, choice.r11, returned, ?_, by simp [failed]⟩
    simp_all [readReturns, or_assoc]

namespace Internal

@[rivet] theorem Access.ofProtection_none : Access.ofProtection 0#64 = some .protNone := rfl
@[rivet] theorem Access.ofProtection_read : Access.ofProtection 1#64 = some .readOnly := rfl
@[rivet] theorem Access.ofProtection_readWrite : Access.ofProtection 3#64 = some .readWrite := rfl

end Internal

-- Private anonymous memory (`MAP_PRIVATE | MAP_ANONYMOUS`), zeroed, at an address Linux picks.
theorem Contract.sysMmap (address : BitVec 64) (access : Access) (size : Nat) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 9#64)
    (flags : initial.registers .r10 = 0x22#64)
    (protection : Access.ofProtection (initial.registers .rdx) = some access)
    (sized : ((initial.registers .rsi).toNat + 4095) / 4096 * 4096 = size) :
    Block initial .all (fun final =>
      (∃ rcx r11 returned, (initial.kernel.Mapped returned size ∧ (initial.registers .r9 &&& 4095#64) = 0#64) ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          memory := initial.memory.storeBytes returned size (fun _ => 0)
          kernel := initial.kernel.setAccess returned size access
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.Except.all code
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, flags, protection, sized, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases allowed : mmapReturns initial.kernel size (initial.registers .r9) choice.returned
  · by_cases failed : 0xfffffffffffff001#64 ≤ choice.returned
    · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [allowed, failed]⟩
    · simp only [allowed, failed, ↓reduceIte]
      simp [mmapReturns, failed] at allowed
      obtain ⟨⟨⟨⟨⟨positive, offsetAligned⟩, low⟩, aligned⟩, below⟩, free⟩ := allowed
      obtain ⟨_, unmapped⟩ := Internal.permits_iff.mp free
      exact .inl ⟨choice.rcx, choice.r11, choice.returned,
        ⟨⟨positive, low, aligned, below, fun other inside => by
          simpa [Region.root_base, Region.root_length] using unmapped other inside.1 inside.2⟩,
          offsetAligned⟩, rfl⟩
  · simp only [allowed, Bool.false_eq_true, ↓reduceIte]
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
    Block initial .all (fun final =>
      (∃ rcx r11,
        final = { ((initial.write .rax 0#64).write .rcx rcx).write .r11 r11 with
          kernel := initial.kernel.setAccess base 4096 access
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.Except.all code
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, protection, aligned, sized, plain, next, BitVec.reduceBEq, Nat.reduceBNe,
    Nat.reduceBEq, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, by simp [zero]⟩
  by_cases failed : 0xfffffffffffff001#64 ≤ choice.returned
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
    Block initial .all (fun final =>
      (∃ rcx r11,
        final = { ((initial.write .rax 0#64).write .rcx rcx).write .r11 r11 with
          kernel := initial.kernel.setAccess base size .unmapped
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step fun _ _ code => Internal.MachineState.Except.all code
  intro choice
  rw [one fetched location choice]
  have empty : (size == 0) = false := by simp; omega
  have wraps : decide ((initial.registers .rdi).toNat + size > 2^63) = false := by simp; omega
  simp only [stepOp, number, aligned, sized, plain, empty, wraps, next, BitVec.reduceBEq, Nat.reduceBNe,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, by simp [zero]⟩
  by_cases failed : 0xfffffffffffff001#64 ≤ choice.returned
  · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [zero, failed]⟩
  · exact .inr ⟨choice.rcx, choice.r11, 0xfffffffffffffff4#64, by decide, by simp [zero, failed]⟩

-- `ARCH_SET_FS`: the `%fs:` base becomes `rsi`, an address below Linux's `TASK_SIZE_MAX`.
theorem Contract.sysArchPrctl (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 158#64)
    (code : initial.registers .rdi = 0x1002#64)
    (user : initial.registers .rsi < 0x7ffffffff000#64) :
    Block initial { registers := [.rax, .rcx, .r11, .fsBase] } (fun final =>
      ∃ rcx r11,
        final = { (((initial.write .rax 0#64).write .rcx rcx).write .r11 r11).write .fsBase
            (initial.registers .rsi) with
          status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by
    rintro _ ⟨_, _, rfl⟩ kept
    exact ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, kept⟩)
  intro choice
  rw [one fetched location choice]
  exact ⟨choice.rcx, choice.r11, by simp [stepOp, number, code, user, next]⟩

-- The thread id, as Linux's `FUTEX_TID_MASK` bounds it. `rdi` is kept for a thread's exit, which
-- no single-threaded program sees.
theorem Contract.sysSetTidAddress (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 218#64) :
    Block initial { registers := [.rax, .rcx, .r11] } (fun final =>
      ∃ rcx r11 returned, (1#64 ≤ returned ∧ returned ≤ 0x3fffffff#64) ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by
    rintro _ ⟨_, _, _, _, rfl⟩ kept
    exact ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, kept⟩)
  intro choice
  rw [one fetched location choice]
  refine ⟨choice.rcx, choice.r11, _, ?_, by simp only [stepOp, number, next]; rfl⟩
  split <;> simp_all

-- `TIOCGWINSZ`: the terminal's 8-byte `struct winsize` goes to `rdx`, or Linux fails, as it does
-- for a descriptor that is not a terminal.
theorem Contract.sysIoctl (address : BitVec 64) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 16#64)
    (request : initial.registers .rsi = 0x5413#64)
    (writable : permits initial.kernel Access.writable (initial.registers .rdx) 8 = true) :
    let buffer := initial.registers .rdx
    Block initial { registers := [.rax, .rcx, .r11], memory := [(buffer.toNat, buffer.toNat + 8)] } (fun final =>
      (∃ (rcx r11 winsize : BitVec 64),
        final = { ((initial.write .rax 0#64).write .rcx rcx).write .r11 r11 with
          memory := initial.memory.storeBytes buffer 8 (littleEndianAt winsize buffer)
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact fun code =>
        ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl,
          (store_except initial _ _ _ code).sameMemory, fun _ _ => rfl, fun _ _ => rfl, code⟩
    · exact fun code => ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, code⟩)
  intro choice
  rw [one fetched location choice]
  simp only [stepOp, number, request, writable, next, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases zero : choice.returned = 0#64
  · exact .inl ⟨choice.rcx, choice.r11, choice.data, by simp [zero]⟩
  by_cases failed : 0xfffffffffffff001#64 ≤ choice.returned
  · exact .inr ⟨choice.rcx, choice.r11, choice.returned, failed, by simp [zero, failed]⟩
  · exact .inr ⟨choice.rcx, choice.r11, 0xffffffffffffffe7#64, by decide, by simp [zero, failed]⟩

namespace Internal

-- What the last `struct iovec` of a known count leaves.
attribute [rivet] Nat.add_zero List.append_nil

@[rivet] theorem iovecLength_zero (memory : Memory) (iov : BitVec 64) : iovecLength memory iov 0 = 0 := rfl
@[rivet] theorem iovecLength_succ (memory : Memory) (iov : BitVec 64) (count : Nat) :
    iovecLength memory iov (count + 1) =
      (readBytes memory (iov + 8#64) 8).toNat + iovecLength memory (iov + 16#64) count := rfl
@[rivet] theorem permitsIovecs_zero (kernel : Kernel) (memory : Memory) (iov : BitVec 64) :
    permitsIovecs kernel memory iov 0 = true := rfl
@[rivet] theorem permitsIovecs_succ (kernel : Kernel) (memory : Memory) (iov : BitVec 64) (count : Nat) :
    permitsIovecs kernel memory iov (count + 1) =
      (permits kernel Access.readable (readBytes memory iov 8) (readBytes memory (iov + 8#64) 8).toNat &&
        permitsIovecs kernel memory (iov + 16#64) count) := rfl
@[rivet] theorem readIovecs_zero (memory : Memory) (iov : BitVec 64) (remaining : Nat) :
    readIovecs memory iov 0 remaining = [] := rfl
@[rivet] theorem readIovecs_succ (memory : Memory) (iov : BitVec 64) (count remaining : Nat) :
    readIovecs memory iov (count + 1) remaining =
      readSlice memory (readBytes memory iov 8) (min (readBytes memory (iov + 8#64) 8).toNat remaining) ++
        readIovecs memory (iov + 16#64) count (remaining - min (readBytes memory (iov + 8#64) 8).toNat remaining) := by
  have none (count : Nat) (iov : BitVec 64) : readIovecs memory iov count 0 = [] := by cases count <;> rfl
  by_cases zero : remaining = 0 <;> simp [readIovecs, zero, none, readSlice]

end Internal

-- `write` of the buffers the `struct iovec`s at `rsi` list, as many as the low 32 bits of `rdx` say.
theorem Contract.sysWritev (address : BitVec 64) (descriptor : BitVec 32) (initial : MachineState)
    {length : Nat}
    (location : initial.status = .running address)
    (fetched : InstructionAt initial.code address length .syscall)
    (number : initial.registers .rax = 20#64)
    (file : (initial.registers .rdi).setWidth 32 = descriptor)
    (count : ((initial.registers .rdx).setWidth 32).toNat ≤ 1024)
    (table : permits initial.kernel Access.readable (initial.registers .rsi)
      (16 * ((initial.registers .rdx).setWidth 32).toNat) = true)
    (buffers : permitsIovecs initial.kernel initial.memory (initial.registers .rsi)
      ((initial.registers .rdx).setWidth 32).toNat = true) :
    let iov := initial.registers .rsi
    let total := iovecLength initial.memory iov ((initial.registers .rdx).setWidth 32).toNat
    Block initial { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        (returned.toNat ≤ total ∧ returned ≤ 0x7ffff000#64 ∧ (total = 0 ∨ returned ≠ 0#64)) ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          files := fun other =>
            if other = descriptor then
              { initial.files descriptor with
                written := (initial.files descriptor).written ++
                  readIovecs initial.memory iov ((initial.registers .rdx).setWidth 32).toNat returned.toNat }
            else initial.files other
          status := .running (address + BitVec.ofNat 64 length) }) ∨
      (∃ rcx r11 returned, 0xfffffffffffff001#64 ≤ returned ∧
        final = { ((initial.write .rax returned).write .rcx rcx).write .r11 r11 with
          status := .running (address + BitVec.ofNat 64 length) })) := by
  apply Block.of_step (by
    rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) code <;>
      exact ⟨fun _ _ out => by simp_all [MachineState.write], fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ => rfl, fun _ out => by first | rfl | simp at out, code⟩)
  intro choice
  rw [one fetched location choice]
  subst file
  have small : ¬1024 < ((initial.registers .rdx).setWidth 32).toNat := by omega
  simp only [stepOp, number, small, table, buffers, next, BitVec.reduceBEq, Bool.false_eq_true, Bool.and_self,
    ↓reduceIte]
  generalize iovecLength initial.memory (initial.registers .rsi) ((initial.registers .rdx).setWidth 32).toNat = total
  have allowed : writeReturns total
      (if writeReturns total choice.returned = true then choice.returned else 0xfffffffffffffffb#64) = true := by
    split <;> simp_all [writeReturns]
  generalize (if writeReturns total choice.returned = true then choice.returned
    else 0xfffffffffffffffb#64) = returned at allowed ⊢
  by_cases failed : 0xfffffffffffff001#64 ≤ returned
  · refine .inr ⟨choice.rcx, choice.r11, returned, failed, ?_⟩
    have none (count : Nat) (iov : BitVec 64) : readIovecs initial.memory iov count 0 = [] := by cases count <;> rfl
    simp only [failed, ite_true, none, List.append_nil, MachineState.write]
    congr 1
    funext other
    split <;> simp_all
  · refine .inl ⟨choice.rcx, choice.r11, returned, ?_, by simp [failed]⟩
    simp_all [writeReturns]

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
    Block initial (destination.changes initial) (· = { initial.writeOperand width destination (initial.readOperand width source) with
      status := .running (address + BitVec.ofNat 64 length) }) := by
  apply Block.of_step (by rintro _ rfl; exact except_congr (writeOperand_except _ _ _ _))
  intro choice
  rw [one fetched location choice]
  simp [stepOp, next, valid, readable, writable, MachineState.readOperand, MachineState.writeOperand,
    MachineState.writeOperand64_setWidth initial destination _ hasWidth]

end Rivet
