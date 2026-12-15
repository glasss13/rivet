module
public import Rivet.Interpreter.Memory
public import Rivet.Interpreter.Files
public import Rivet.Interpreter.Decode
-- The machine state and the executable interpreter: `step` and `execute`.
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

-- What a step does not determine: the flags an instruction leaves undefined, what a system call
-- leaves in `rcx`, `r11`, `rax`, and any bytes it writes into user memory.
structure ArbitraryValues where
  signFlag : Bool
  zeroFlag : Bool
  carryFlag : Bool
  overflowFlag : Bool
  rcx : BitVec 64
  r11 : BitVec 64
  returned : BitVec 64
  bytes : Memory

abbrev ArbitraryChoices := Nat → ArbitraryValues

def ArbitraryChoices.drop (choices : ArbitraryChoices) (count : Nat) : ArbitraryChoices :=
  fun index => choices (count + index)

-- A Linux x86-64 error return (`-4095` to `-1`), excluding `-ENOSYS` (`-38`), which an
-- implemented system call never returns.
def syscallError (returned : BitVec 64) : Bool :=
  0xfffffffffffff001#64 ≤ returned && returned != 0xffffffffffffffda#64

-- A path without a terminator in the first PATH_MAX bytes cannot be opened.
def readPath (memory : Memory) (pointer : BitVec 64) : Path :=
  (readSlice memory pointer 4096).takeWhile (· != 0)

-- What a returning `write` of `count` bytes may return under Rivet's environment assumptions (no
-- blocking forever, no `SIGPIPE`/`SIGXFSZ`, and no 0-byte return for `count > 0`): at most `count`
-- and at most 0x7ffff000 bytes, nonzero unless `count` is zero; or a system call error.
def writeReturns (count : Nat) (returned : BitVec 64) : Bool :=
  (returned.toNat ≤ count && returned ≤ 0x7ffff000#64 && (count == 0 || returned != 0#64)) ||
    syscallError returned

-- `writev`'s `count` `struct iovec`s at `iov`, 16 bytes each: a buffer's address and its length.
def iovecs (memory : Memory) (iov : BitVec 64) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | count + 1 => (readLittleEndian memory iov 8, (readLittleEndian memory (iov + 8#64) 8).toNat) ::
      iovecs memory (iov + 16#64) count

-- The first `remaining` bytes of `slices`, in order.
def readSlices (memory : Memory) : List (BitVec 64 × Nat) → Nat → List (Fin 256)
  | [], _ => []
  | [(buffer, length)], remaining => readSlice memory buffer (min length remaining)
  | (buffer, length) :: rest, remaining =>
    let taken := min length remaining
    readSlice memory buffer taken ++ readSlices memory rest (remaining - taken)

-- `bytes` in order across the buffers of `slices`, each holding as many as it fits; past them, a
-- buffer holds what it held.
def storeSlices (memory : Memory) (bytes : List (Fin 256)) : List (BitVec 64 × Nat) → Memory
  | [] => memory
  | (buffer, length) :: rest =>
    storeSlices (memory.storeBytes buffer length (bytesAt (bytes.take length) buffer memory))
      (bytes.drop length) rest

-- What a returning `read` of `count` bytes from a file with `available` unread bytes may return under
-- the same assumptions: as for `write`, but at most `available`, and zero only at the end of the file.
def readReturns (available count : Nat) (returned : BitVec 64) : Bool :=
  (returned.toNat ≤ count && returned ≤ 0x7ffff000#64 && returned.toNat ≤ available &&
    (count == 0 || available == 0 || returned != 0#64)) ||
    syscallError returned

-- `size` bytes at `base`, mapped from `offset`, as Linux allows: a whole number of pages from a page
-- at or past the first, ending at or before 2^63.
def mmapFits (size : Nat) (offset base : BitVec 64) : Bool :=
  0 < size && (offset &&& 4095#64) == 0#64 && 4096 ≤ base.toNat && base.toNat % 4096 == 0 &&
    base.toNat + size ≤ 2^63

-- What `mmap` may return: an error, or where it mapped the bytes, `base` when `fixed`, and otherwise
-- an address where nothing was.
def mmapReturns (kernel : Kernel) (fixed : Bool) (base : BitVec 64) (size : Nat) (offset returned : BitVec 64) :
    Bool :=
  syscallError returned ||
    (mmapFits size offset returned &&
      if fixed then returned == base else permits kernel (· == .unmapped) returned size)

def MachineState.writeRegister (state : MachineState) (register : Reg) (value : BitVec 64) : MachineState :=
  { state with registers := fun otherRegister =>
      if otherRegister = register then value else state.registers otherRegister }

private def next (nextAddress : BitVec 64) (state : MachineState) : MachineState :=
  { state with status := .running nextAddress }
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

private def BinaryOp.writes : BinaryOp → Bool
  | .cmp | .test => false
  | _ => true

private def BinaryOp.result (operation : BinaryOp) (left right : BitVec width) (carryIn : Bool) : BitVec width :=
  match operation with
  | .add => left + right
  | .adc => left + right + (if carryIn then 1 else 0)
  | .sub | .cmp => left - right
  | .sbb => left - right - (if carryIn then 1 else 0)
  | .and | .test => left &&& right
  | .or => left ||| right
  | .xor => left ^^^ right

private def BinaryOp.carry (operation : BinaryOp) (left right result : BitVec width) (carryIn : Bool) : Bool :=
  match operation with
  | .add => result < left
  | .adc => result < left || (carryIn && result == left)
  | .sub | .cmp => left < right
  | .sbb => left < right || (carryIn && left == right)
  | _ => false

private def BinaryOp.overflow (operation : BinaryOp) (left right result : BitVec width) (carryIn : Bool) : Bool :=
  match operation with
  | .add => left.saddOverflow right
  | .adc => result.toInt != left.toInt + right.toInt + (if carryIn then 1 else 0)
  | .sub | .cmp => left.ssubOverflow right
  | .sbb => result.toInt != left.toInt - right.toInt - (if carryIn then 1 else 0)
  | _ => false

private def MachineState.binary (state : MachineState) (operation : BinaryOp) (destination source : Operand) (nextAddress : BitVec 64) : MachineState :=
  if validBinary operation destination source && state.canRead destination && state.canRead source &&
      (!operation.writes || state.canWrite destination) then
    let width := destination.width.getD .qword
    let left := (state.readOperand64 destination).setWidth width.bits
    let right := (state.readOperand64 source).setWidth width.bits
    let result := operation.result left right state.carryFlag
    let updated := if operation.writes then state.writeOperand64 destination (result.setWidth 64) else state
    next nextAddress { updated with
      zeroFlag := result == 0
      signFlag := result.msb
      carryFlag := operation.carry left right result state.carryFlag
      overflowFlag := operation.overflow left right result state.carryFlag }
  else { state with status := .fault }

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

private def stepOp (operation : Op) (nextAddress : BitVec 64) (state : MachineState) (choice : ArbitraryValues) : MachineState :=
  match operation with
  | .nop => next nextAddress state
  | .movd destination source =>
    let value := ((state.registers source.parent).setWidth 32).setWidth 128
    next nextAddress { state with xmmRegisters := fun register =>
      if register = destination then value else state.xmmRegisters register }
  | .xmm operation destination source =>
    let value := operation.result (state.xmmRegisters destination) (state.xmmRegisters source)
    next nextAddress { state with xmmRegisters := fun register =>
      if register = destination then value else state.xmmRegisters register }
  | .loadXmm aligned destination source =>
    let address := source.evaluate state.registers
    if aligned && address.toNat % 16 != 0 then { state with status := .fault }
    else if permits state.kernel Access.readable address 16 then
      let value := readLittleEndian state.memory address 16
      next nextAddress { state with
        xmmRegisters := fun register => if register = destination then value else state.xmmRegisters register }
    else { state with status := .fault }
  | .storeXmm aligned destination source =>
    let address := destination.evaluate state.registers
    if aligned && address.toNat % 16 != 0 then { state with status := .fault }
    else if permits state.kernel Access.writable address 16 then
      let value := state.xmmRegisters source
      next nextAddress { state with memory := state.memory.storeBytes address 16 (littleEndianAt value address) }
    else { state with status := .fault }
  | .binary operation destination source => state.binary operation destination source nextAddress
  | .shift operation destination count =>
    if validShift destination count then
      let width := destination.width.getD .qword
      -- The count is masked to 5 bits, or 6 for qword.
      let count := ((state.readOperand64 count).setWidth 8).toNat % if width == .qword then 64 else 32
      let value := (state.readOperand64 destination).setWidth width.bits
      let result : BitVec width.bits := match operation with
        | .shl => BitVec.shiftLeft value count
        | .shr => BitVec.ushiftRight value count
        | .sar => value.sshiftRight count
      -- Even a zero-count r32 shift clears the upper half of its parent register.
      let updated := state.writeOperand64 destination (result.setWidth 64)
      if count == 0 then next nextAddress updated else
        next nextAddress { updated with
          -- The last bit shifted out. A byte or word shifted by its width or more: `sar` shifts out
          -- copies of the sign, and the carry is undefined for `shl` and `shr`.
          carryFlag := match operation with
            | .shl => if count < width.bits then value.getLsbD (width.bits - count) else choice.carryFlag
            | .shr => if count < width.bits then value.getLsbD (count - 1) else choice.carryFlag
            | .sar => value.getLsbD (min (count - 1) (width.bits - 1))
          zeroFlag := result.toNat == 0
          signFlag := result.msb
          overflowFlag := if count == 1 then
              match operation with | .shl => result.msb != value.msb | .shr => value.msb | .sar => false
            else choice.overflowFlag }
    else { state with status := .fault }
  -- Masked as a shift's count, then modulo the width. Only the carry and overflow flags change: the
  -- carry is the bit that went around last.
  | .rotate operation destination count =>
    if validShift destination count then
      let width := destination.width.getD .qword
      let count := ((state.readOperand64 count).setWidth 8).toNat % if width == .qword then 64 else 32
      let value := (state.readOperand64 destination).setWidth width.bits
      let result : BitVec width.bits := match operation with
        | .rol => value.rotateLeft count
        | .ror => value.rotateRight count
      let updated := state.writeOperand64 destination (result.setWidth 64)
      if count == 0 then next nextAddress updated else
        let carry := match operation with | .rol => result.getLsbD 0 | .ror => result.msb
        next nextAddress { updated with
          carryFlag := carry
          overflowFlag := if count == 1 then
              match operation with | .rol => result.msb != carry | .ror => result.msb != result.getMsbD 1
            else choice.overflowFlag }
    else { state with status := .fault }
  | .imul destination source immediate =>
    if validImul destination source immediate && state.canRead source then
      let width := (destination.width.getD .qword).bits
      let sourceValue := (state.readOperand64 source).setWidth width
      let multiplier := match immediate with
        | none => (state.readOperand64 destination).setWidth width
        | some value => BitVec.ofInt width value
      let product := sourceValue.toInt * multiplier.toInt
      let result := sourceValue * multiplier
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        carryFlag := result.toInt != product
        overflowFlag := result.toInt != product
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  -- `rdx:rax` is `rax` times the source, signed or not. The carry and overflow flags say whether
  -- the product needed `rdx`.
  | .mul signed source =>
    let low := state.registers .rax * state.registers source
    let product := if signed then (state.registers .rax).signExtend 128 * (state.registers source).signExtend 128
      else (state.registers .rax).setWidth 128 * (state.registers source).setWidth 128
    let high := (product >>> 64).setWidth 64
    let wide := if signed then product != low.signExtend 128 else high != 0
    next nextAddress { (state.writeRegister .rax low).writeRegister .rdx high with
      carryFlag := wide
      overflowFlag := wide
      signFlag := choice.signFlag
      zeroFlag := choice.zeroFlag }
  -- `rdx:rax` divided by the source, unsigned; `#DE` when the quotient does not fit the width,
  -- which is when the high half is not below the divisor (a zero divisor among them).
  | .div source =>
    let width := (source.width.getD .qword).bits
    let high := ((state.registers .rdx).setWidth width).toNat
    let divisor := ((state.readOperand64 source).setWidth width).toNat
    if (source.width == some .dword || source.width == some .qword) && state.canRead source &&
        high < divisor then
      let dividend := high * 2^width + ((state.registers .rax).setWidth width).toNat
      next nextAddress { (state.writeRegister .rax (BitVec.ofNat 64 (dividend / divisor))).writeRegister .rdx
          (BitVec.ofNat 64 (dividend % divisor)) with
        carryFlag := choice.carryFlag
        overflowFlag := choice.overflowFlag
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  | .tzcnt destination source =>
    if validConditionalMove destination source && state.canRead source then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 source).setWidth width
      let result := value.ctz
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        carryFlag := value.toNat == 0
        zeroFlag := result.toNat == 0
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- The index of the source's highest set bit. AMD documents that a zero source leaves the whole
  -- destination register as it was, even at 32 bits, and compilers rely on it.
  | .bsr destination source =>
    if validConditionalMove destination source && state.canRead source then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 source).setWidth width
      let updated := if value.toNat == 0 then state
        else state.writeOperand64 destination ((BitVec.ofNat width (width - 1 - value.clz.toNat)).setWidth 64)
      next nextAddress { updated with
        zeroFlag := value.toNat == 0
        carryFlag := choice.carryFlag
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- The bit of the base at the index, modulo its width, goes to the carry.
  | .bt base index =>
    if validBt base index then
      let width := (base.width.getD .qword).bits
      let value := (state.readOperand64 base).setWidth width
      next nextAddress { state with
        carryFlag := value.getLsbD (((state.readOperand64 index).setWidth width).toNat % width)
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- `rax` at the width compared with the destination, as `cmp`: equal, the source goes to the
  -- destination; not, the destination goes to `rax`. A memory destination is written either way.
  | .cmpxchg destination source =>
    if validCmpxchg destination source && state.canRead destination && state.canWrite destination then
      let width := destination.width.getD .qword
      let accumulator := (state.readOperand64 width.accumulator).setWidth width.bits
      let value := (state.readOperand64 destination).setWidth width.bits
      let updated := if accumulator == value then state.writeOperand64 destination (state.readOperand64 source)
        else state.writeOperand64 width.accumulator (value.setWidth 64)
      next nextAddress { updated with
        zeroFlag := accumulator == value
        carryFlag := accumulator < value
        overflowFlag := accumulator.ssubOverflow value
        signFlag := (accumulator - value).msb }
    else { state with status := .fault }
  | .lea destination address =>
    if validLea destination then next nextAddress (state.writeOperand64 destination (address.evaluate state.registers))
    else { state with status := .fault }
  | .movzx destination source =>
    if (source.width == some .byte || source.width == some .word) && state.canRead source then
      next nextAddress (state.writeRegister destination.parent (state.readOperand64 source))
    else { state with status := .fault }
  | .movsx destination source =>
    if validMovsx destination source && state.canRead source then
      let width := (source.width.getD .qword).bits
      next nextAddress (state.writeOperand64 destination (((state.readOperand64 source).setWidth width).signExtend 64))
    else { state with status := .fault }
  | .mov destination source =>
    if validMove destination source && state.canRead source && state.canWrite destination then
      -- Read and address calculation use the pre-instruction registers, including aliases.
      next nextAddress (state.writeOperand64 destination (state.readOperand64 source))
    else { state with status := .fault }
  | .not destination =>
    if state.canRead destination && state.canWrite destination then
      next nextAddress (state.writeOperand64 destination (~~~(state.readOperand64 destination)))
    else { state with status := .fault }
  | .neg destination =>
    if state.canRead destination && state.canWrite destination then
      let width := destination.width.getD .qword
      let value := (state.readOperand64 destination).setWidth width.bits
      let result := 0#width.bits - value
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        zeroFlag := result == 0#width.bits, signFlag := result.msb, carryFlag := 0#width.bits < value,
        overflowFlag := (0#width.bits).ssubOverflow value }
    else { state with status := .fault }
  | .inc destination =>
    if state.canRead destination && state.canWrite destination then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 destination).setWidth width
      let result := value + 1#width
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        zeroFlag := result.toNat == 0, signFlag := result.msb, overflowFlag := value.saddOverflow 1#width }
    else { state with status := .fault }
  | .dec destination =>
    if state.canRead destination && state.canWrite destination then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 destination).setWidth width
      let result := value - 1#width
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        zeroFlag := result.toNat == 0, signFlag := result.msb, overflowFlag := value.ssubOverflow 1#width }
    else { state with status := .fault }
  | .jmp target =>
    if target.width.getD .qword == .qword && state.canRead target then
      { state with status := .running (state.readOperand64 target) }
    else { state with status := .fault }
  | .jcc condition target =>
    if condition.holds state then { state with status := .running target } else next nextAddress state
  | .setcc condition destination =>
    if destination.width == some .byte && state.canWrite destination then
      next nextAddress (state.writeOperand64 destination (if condition.holds state then 1 else 0))
    else { state with status := .fault }
  | .cmovcc condition destination source =>
    -- Memory sources are read even when the condition is false. Writing the old
    -- destination through its operand also clears the upper half of r32.
    if validConditionalMove destination source && state.canRead source then
      let value := if condition.holds state then state.readOperand64 source else state.readOperand64 destination
      next nextAddress (state.writeOperand64 destination value)
    else { state with status := .fault }
  | .push source =>
    let pointer := state.registers .rsp - 8#64
    if source.width.getD .qword == .qword && state.canRead source &&
        permits state.kernel Access.writable pointer 8 then
      -- The source is read before the pointer moves: PUSH RSP stores the original pointer, and
      -- `push [rsp+8]` reads the old slot.
      next nextAddress ((state.writeMemory pointer .qword (state.readOperand64 source)).writeRegister .rsp pointer)
    else { state with status := .fault }
  | .pop destination =>
    let address := state.registers .rsp
    if permits state.kernel Access.readable address 8 then
      -- Write the destination last: POP RSP replaces the incremented pointer.
      let result := (state.writeRegister .rsp (state.registers .rsp + 8#64)).writeRegister destination
        (readLittleEndian state.memory address 8)
      next nextAddress result
    else { state with status := .fault }
  | .call target =>
    let pointer := state.registers .rsp - 8#64
    if target.width.getD .qword == .qword && state.canRead target then
      if permits state.kernel Access.writable pointer 8 then
        -- The target is read before the return address is pushed: `call [rsp-8]` reads the old slot.
        { (state.writeMemory pointer .qword nextAddress).writeRegister .rsp pointer with
          status := .running (state.readOperand64 target) }
      else { state with status := .fault }
    else { state with status := .fault }
  | .ret =>
    let address := state.registers .rsp
    if permits state.kernel Access.readable address 8 then
      { state.writeRegister .rsp (state.registers .rsp + 8#64) with
        status := .running (readLittleEndian state.memory address 8) }
    else { state with status := .fault }
  | .leave =>
    let address := state.registers .rbp
    if permits state.kernel Access.readable address 8 then
      next nextAddress ((state.writeRegister .rsp (address + 8#64)).writeRegister .rbp (readLittleEndian state.memory address 8))
    else { state with status := .fault }
  -- One element from `rsi` to `rdi`, both moving on by its width: Rivet takes the direction flag
  -- clear, as the ABI keeps it. `rep` does nothing while `rcx` is zero, and otherwise one element
  -- per step, staying on the instruction while `rcx` is left nonzero, as a single-step trap sees it.
  | .movs width repeated =>
    let count := state.registers .rcx
    let source := state.registers .rsi
    let destination := state.registers .rdi
    if repeated && count == 0 then next nextAddress state
    else if permits state.kernel Access.readable source width.bytes &&
        permits state.kernel Access.writable destination width.bytes then
      let moved := ((state.writeMemory destination width (readLittleEndian state.memory source width.bytes)).writeRegister
        .rsi (source + BitVec.ofNat 64 width.bytes)).writeRegister .rdi (destination + BitVec.ofNat 64 width.bytes)
      if !repeated then next nextAddress moved
      else
        let counted := moved.writeRegister .rcx (count - 1)
        if count == 1 then next nextAddress counted else counted
    else { state with status := .fault }
  -- `rax` at the width stored to `rdi`, as `movs` stores.
  | .stos width repeated =>
    let count := state.registers .rcx
    let destination := state.registers .rdi
    if repeated && count == 0 then next nextAddress state
    else if permits state.kernel Access.writable destination width.bytes then
      let stored := (state.writeMemory destination width (state.registers .rax)).writeRegister
        .rdi (destination + BitVec.ofNat 64 width.bytes)
      if !repeated then next nextAddress stored
      else
        let counted := stored.writeRegister .rcx (count - 1)
        if count == 1 then next nextAddress counted else counted
    else { state with status := .fault }
  | .syscall =>
    -- Linux `exit_group`, number 231: the process ends with the low byte of `rdi` as its exit code.
    if state.registers .rax == 231#64 then { state with status := .exited ((state.registers .rdi).setWidth 8) }
    -- Linux `write`, number 1: the bytes it accepted from `rsi` go to the descriptor in `edi`. An
    -- unreadable buffer faults (conservative vs Linux `-EFAULT`/short count); a disallowed return is
    -- taken as `-EIO`.
    else if state.registers .rax == 1#64 then
      let descriptor := (state.registers .rdi).setWidth 32
      let buffer := state.registers .rsi
      let count := state.registers .rdx
      if !state.files.writable descriptor then
        next nextAddress (((state.writeRegister .rax 0xfffffffffffffff7#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if permits state.kernel Access.readable buffer count.toNat then
        let returned := if writeReturns count.toNat choice.returned then choice.returned else 0xfffffffffffffffb#64
        next nextAddress { ((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
          files := if 0xfffffffffffff001#64 ≤ returned then state.files else
            state.files.put descriptor (readSlice state.memory buffer returned.toNat) }
      else { state with status := .fault }
    -- Linux `read`, number 0: the bytes it returned from the descriptor in `edi` go to `rsi`. An
    -- unwritable buffer faults, as for `write`.
    else if state.registers .rax == 0#64 then
      let descriptor := (state.registers .rdi).setWidth 32
      let buffer := state.registers .rsi
      let count := state.registers .rdx
      if !state.files.readable descriptor then
        next nextAddress (((state.writeRegister .rax 0xfffffffffffffff7#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if permits state.kernel Access.writable buffer count.toNat then
        let unread := state.files.unread descriptor
        let returned := if readReturns unread.length count.toNat choice.returned then choice.returned
          else 0xfffffffffffffffb#64
        let taken := if 0xfffffffffffff001#64 ≤ returned then 0 else returned.toNat
        let bytes := (unread.take taken).toArray
        next nextAddress { ((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
          memory := state.memory.storeBytes buffer count.toNat (Internal.arrayAt bytes buffer state.memory)
          files := if 0xfffffffffffff001#64 ≤ returned then state.files else
            state.files.consume descriptor taken }
      else { state with status := .fault }
    -- Linux `mmap`, number 9, of private anonymous memory (`MAP_PRIVATE | MAP_ANONYMOUS`, 0x22), zeroed,
    -- at an address Linux picks; or, with `MAP_FIXED` (0x32), at `rdi`, in place of what was there,
    -- which must not be code: the code is kept as for `munmap`.
    else if state.registers .rax == 9#64 then
      match Access.ofProtection (state.registers .rdx) with
      | some access =>
        let fixed := state.registers .r10 == 0x32#64
        if state.registers .r10 == 0x22#64 || fixed then
          let base := state.registers .rdi
          let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
          let offset := state.registers .r9
          if fixed && mmapFits size offset base &&
              !permits state.kernel (fun access => !access.executable) base size then
            { state with status := .fault }
          else
            let returned :=
              if mmapReturns state.kernel fixed base size offset choice.returned then
                choice.returned
              else if size == 0 || (offset &&& 4095#64) != 0#64 || fixed && !mmapFits size offset base then
                0xffffffffffffffea#64
              else 0xfffffffffffffff4#64
            if 0xfffffffffffff001#64 ≤ returned then
              next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
            else
              next nextAddress { ((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
                memory := state.memory.storeBytes returned size (fun _ => 0)
                kernel := state.kernel.setAccess returned size access }
        else { state with status := .fault }
      | none => { state with status := .fault }
    -- One page: multi-VMA `mprotect` on Linux can fail after updating leading pages.
    else if state.registers .rax == 10#64 then
      match Access.ofProtection (state.registers .rdx) with
      | some access =>
        let base := state.registers .rdi
        let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
        if base.toNat % 4096 != 0 then
          let returned := if syscallError choice.returned then choice.returned
            else 0xffffffffffffffea#64
          next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
        else if size == 0 then
          next nextAddress (((state.writeRegister .rax 0#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
        else if size == 4096 &&
            permits state.kernel (fun access => access.mapped && !access.executable) base 4096 then
          let returned := if choice.returned == 0#64 || syscallError choice.returned then
              choice.returned
            else 0xfffffffffffffff4#64
          if returned == 0#64 then
            next nextAddress { ((state.writeRegister .rax 0#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
              kernel := state.kernel.setAccess base 4096 access }
          else next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
        else { state with status := .fault }
      | none => { state with status := .fault }
    else if state.registers .rax == 11#64 then
      let base := state.registers .rdi
      let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
      if base.toNat % 4096 != 0 || size == 0 || base.toNat + size > 2^63 then
        let returned := if syscallError choice.returned then choice.returned
          else 0xffffffffffffffea#64
        next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if permits state.kernel (fun access => !access.executable) base size then
        let returned := if choice.returned == 0#64 || syscallError choice.returned then
            choice.returned
          else 0xfffffffffffffff4#64
        if returned == 0#64 then
          next nextAddress { ((state.writeRegister .rax 0#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
            kernel := state.kernel.setAccess base size .unmapped }
        else next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else { state with status := .fault }
    -- Linux `brk`, number 12: the program break moves to `rdi`, never below where it started, and the
    -- pages between the two breaks are mapped, zeroed, or unmapped; or it stays, as for `brk(0)`, which
    -- asks where it is. Either way Linux returns where it is. Pages it unmaps are zeroed too: no one
    -- reads them again before a mapping zeroes them.
    else if state.registers .rax == 12#64 then
      let target := state.registers .rdi
      let current := state.kernel.programBreak
      let oldPage := (current.toNat + 4095) / 4096 * 4096
      let newPage := (target.toNat + 4095) / 4096 * 4096
      let grows := oldPage ≤ newPage
      let base := BitVec.ofNat 64 (min oldPage newPage)
      let size := max oldPage newPage - min oldPage newPage
      if state.kernel.breakStart ≤ target && newPage ≤ 2^63 && choice.returned == target &&
          if grows then permits state.kernel (· == .unmapped) base size
          else oldPage ≤ 2^63 && permits state.kernel (fun access => !access.executable) base size then
        next nextAddress { ((state.writeRegister .rax target).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
          memory := state.memory.storeBytes base size (fun _ => 0)
          kernel := (state.kernel.setBreak target).setAccess base size (if grows then .readWrite else .unmapped) }
      else next nextAddress (((state.writeRegister .rax current).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
    -- Linux `arch_prctl`, number 158, as `ARCH_SET_FS` (0x1002) to an address below Linux's
    -- `TASK_SIZE_MAX`: the `%fs:` base becomes `rsi`.
    else if state.registers .rax == 158#64 then
      if state.registers .rdi == 0x1002#64 && state.registers .rsi < 0x7ffffffff000#64 then
        next nextAddress
          ((((state.writeRegister .rax 0#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11).writeRegister .fsBase (state.registers .rsi))
      else { state with status := .fault }
    -- Linux `set_tid_address`, number 218: returns the calling thread's id. The model omits exit-time clearing.
    else if state.registers .rax == 218#64 then
      next nextAddress (((state.writeRegister .rax state.kernel.tid).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
    -- Linux `ioctl`, number 16, as `TIOCGWINSZ` (0x5413): writes the terminal's 8-byte `struct winsize`
    -- to `rdx`, or fails (`-ENOTTY` when the descriptor is not a terminal).
    else if state.registers .rax == 16#64 then
      let descriptor := (state.registers .rdi).setWidth 32
      if !(state.files.descriptors descriptor).isSome then
        next nextAddress (((state.writeRegister .rax 0xfffffffffffffff7#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if (state.registers .rsi).setWidth 32 == 0x5413#32 &&
          permits state.kernel Access.writable (state.registers .rdx) 8 then
        let returned := if choice.returned == 0#64 || syscallError choice.returned then
            choice.returned
          else 0xffffffffffffffe7#64
        if returned == 0#64 then
          next nextAddress { ((state.writeRegister .rax 0#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
            memory := state.memory.storeBytes (state.registers .rdx) 8 choice.bytes }
        else next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else { state with status := .fault }
    -- Linux `writev`, number 20: `write` of the `rdx` buffers `rsi` lists, up to `UIO_MAXIOV` (1024).
    else if state.registers .rax == 20#64 then
      let descriptor := (state.registers .rdi).setWidth 32
      let iov := state.registers .rsi
      let count := (state.registers .rdx).toNat
      let slices := iovecs state.memory iov count
      if !state.files.writable descriptor then
        next nextAddress (((state.writeRegister .rax 0xfffffffffffffff7#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if count ≤ 1024 && permits state.kernel Access.readable iov (16 * count) &&
          slices.all fun slice => permits state.kernel Access.readable slice.1 slice.2 then
        let total := (slices.map Prod.snd).sum
        let returned := if writeReturns total choice.returned then choice.returned else 0xfffffffffffffffb#64
        next nextAddress { ((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
          files := if 0xfffffffffffff001#64 ≤ returned then state.files else
            state.files.put descriptor (readSlices state.memory slices returned.toNat) }
      else { state with status := .fault }
    -- Linux `readv`, number 19: `read` into the `rdx` buffers `rsi` lists, in order, as for `writev`.
    else if state.registers .rax == 19#64 then
      let descriptor := (state.registers .rdi).setWidth 32
      let iov := state.registers .rsi
      let count := (state.registers .rdx).toNat
      let slices := iovecs state.memory iov count
      if !state.files.readable descriptor then
        next nextAddress (((state.writeRegister .rax 0xfffffffffffffff7#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if count ≤ 1024 && permits state.kernel Access.readable iov (16 * count) &&
          slices.all fun slice => permits state.kernel Access.writable slice.1 slice.2 then
        let total := (slices.map Prod.snd).sum
        let unread := state.files.unread descriptor
        let returned := if readReturns unread.length total choice.returned then choice.returned
          else 0xfffffffffffffffb#64
        let taken := if 0xfffffffffffff001#64 ≤ returned then 0 else returned.toNat
        next nextAddress { ((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
          memory := storeSlices state.memory (unread.take taken) slices
          files := if 0xfffffffffffff001#64 ≤ returned then state.files else
            state.files.consume descriptor taken }
      else { state with status := .fault }
    -- Linux `lseek`, number 8, as `SEEK_SET`, `SEEK_CUR` or `SEEK_END`: the descriptor in `edi`
    -- moves by `rsi` to the position it returns, or fails (`-ESPIPE` for a stream).
    else if state.registers .rax == 8#64 then
      let descriptor := (state.registers .rdi).setWidth 32
      let whence := (state.registers .rdx).setWidth 32
      if !(state.files.descriptors descriptor).isSome then
        next nextAddress (((state.writeRegister .rax 0xfffffffffffffff7#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else if whence ≤ 2#32 then
        match state.files.seek descriptor (state.registers .rsi).toInt whence with
        | some (position, file) =>
          if choice.returned == BitVec.ofNat 64 position then
            next nextAddress { ((state.writeRegister .rax choice.returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
              files := state.files.setDescriptor descriptor (some file) }
          else
            let returned := if syscallError choice.returned then choice.returned
              else 0xfffffffffffffff7#64
            next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
        | none =>
          let returned := if syscallError choice.returned then choice.returned
            else 0xffffffffffffffe3#64
          next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else { state with status := .fault }
    -- Linux `sched_getaffinity`, number 204, of the calling thread (`rdi` zero): the CPUs it may run
    -- on, a mask in the `rsi` bytes at `rdx`, of which Linux writes the first `rax`; or it fails. A
    -- running thread may run somewhere, so the mask is never empty.
    else if state.registers .rax == 204#64 then
      let size := (state.registers .rsi).toNat
      let mask := state.registers .rdx
      if state.registers .rdi == 0#64 && permits state.kernel Access.writable mask size then
        let written := (readSlice choice.bytes mask size).take choice.returned.toNat
        if choice.returned.toNat ≤ size && written.any (· != 0) then
          next nextAddress { ((state.writeRegister .rax choice.returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
            memory := state.memory.storeBytes mask size (bytesAt written mask state.memory) }
        else
          let returned := if syscallError choice.returned then choice.returned
            else 0xffffffffffffffea#64
          next nextAddress (((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
      else { state with status := .fault }
    -- Linux releases the descriptor even if close reports a late I/O error.
    else if state.registers .rax == 3#64 then
      let fd := (state.registers .rdi).setWidth 32
      let returned := if (state.files.descriptors fd).isNone then 0xfffffffffffffff7#64
        else if choice.returned == 0#64 || (syscallError choice.returned && choice.returned != 0xfffffffffffffff7#64)
          then choice.returned else 0xfffffffffffffffb#64
      next nextAddress { ((state.writeRegister .rax returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
        files := state.files.setDescriptor fd none }
    -- Linux open, number 2. O_RDONLY with optional O_LARGEFILE. A flat namespace of
    -- regular files, with any free nonnegative descriptor allowed on success.
    else if state.registers .rax == 2#64 then
      let pointer := state.registers .rdi
      let flags := (state.registers .rsi).setWidth 32
      let path := readPath state.memory pointer
      if (flags = 0#32 ∨ flags = 0x8000#32) ∧
          permits state.kernel Access.readable pointer (min (path.length + 1) 4096) = true then
        let error := if syscallError choice.returned then choice.returned else 0xfffffffffffffffe#64
        let failed := next nextAddress
          (((state.writeRegister .rax error).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
        match state.files.names path with
        | none => failed
        | some id =>
          let fd := choice.returned.setWidth 32
          if path ≠ [] ∧ path.length < 4096 ∧ (state.files.contents id).isRegular = true ∧
              choice.returned < 0x80000000#64 ∧ state.files.descriptors fd = none then
            next nextAddress { ((state.writeRegister .rax choice.returned).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
              files := state.files.setDescriptor fd (some ⟨id, 0, .readOnly⟩) }
          else failed
      else { state with status := .fault }
    -- Linux `clock_gettime`, number 228, of a clock Linux always has, 0 to 7 (`CLOCK_REALTIME` to
    -- `CLOCK_BOOTTIME`): some time in the 16-byte `struct timespec` at `rsi`, its nanoseconds below a
    -- second. An unwritable one faults, as for `read`.
    else if state.registers .rax == 228#64 then
      let time := state.registers .rsi
      if (state.registers .rdi).setWidth 32 ≤ 7#32 && permits state.kernel Access.writable time 16 then
        let bytes := if (readLittleEndian choice.bytes (time + 8#64) 8).toNat < 1000000000 then choice.bytes
          else fun _ => 0
        next nextAddress { ((state.writeRegister .rax 0#64).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11 with
          memory := state.memory.storeBytes time 16 bytes }
      else { state with status := .fault }
    else { state with status := .fault }

def MachineState.code (state : MachineState) : Code := fun address =>
  if (state.kernel.access address).executable then some (state.memory address) else none

@[no_expose] def step (state : MachineState) (choice : ArbitraryValues) : MachineState :=
  match state.status with
  | .running address => match state.code.fetch address with
    | some (length, operation) => stepOp operation (address + BitVec.ofNat 64 length) state choice
    | none => { state with status := .fault }
  | _ => state

@[no_expose, irreducible] def execute (steps : Nat) (state : MachineState) (choices : ArbitraryChoices) : MachineState :=
  match steps with
  | 0 => state
  | remainingSteps+1 => execute remainingSteps (step state (choices 0)) (choices.drop 1)

abbrev MachineState.returnAddress (state : MachineState) : BitVec 64 :=
  readLittleEndian state.memory (state.registers .rsp) 8

end Rivet
