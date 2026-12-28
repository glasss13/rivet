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

-- Implemented syscalls exclude ENOSYS (−38) and run without signal interruptions (EINTR, −4).
def syscallError (returned : BitVec 64) : Bool :=
  0xfffffffffffff001#64 ≤ returned && (returned != 0xffffffffffffffda#64 && returned != 0xfffffffffffffffc#64)

-- Each step supplies the undefined flags and external syscall results.
structure ArbitraryValues where
  signFlag : Bool
  zeroFlag : Bool
  carryFlag : Bool
  overflowFlag : Bool
  rcx : BitVec 64
  r11 : BitVec 64
  returned : BitVec 64
  -- Used when `returned` is not a possible result of a successful call.
  error : { code : BitVec 64 // syscallError code = true }
  bytes : Memory
  -- Linux can remove the old mapping before a MAP_FIXED call fails.
  lost : Bool

abbrev ArbitraryChoices := Nat → ArbitraryValues

def ArbitraryChoices.drop (choices : ArbitraryChoices) (count : Nat) : ArbitraryChoices :=
  fun index => choices (index + count)

private def ArbitraryValues.errorExceptEBADF (choice : ArbitraryValues) : BitVec 64 :=
  if choice.error.val == 0xfffffffffffffff7#64 then 0xfffffffffffffffb#64 else choice.error

def openForOutput (flags : BitVec 32) : Bool :=
  let O_WRONLY := 1#32
  let O_CREAT := 0x40#32
  let O_TRUNC := 0x200#32
  let O_LARGEFILE := 0x8000#32
  let mode := flags &&& ~~~O_LARGEFILE
  mode == (O_WRONLY ||| O_CREAT ||| O_TRUNC) || mode == (O_WRONLY ||| O_CREAT ||| appendFlag)

def FileSystem.matchesStat (fs : FileSystem) (fd : BitVec 32) (buffer : BitVec 64) (bytes : Memory) : Bool :=
  match fs.descriptors fd with
  | none => false
  | some o =>
    let kind := readLittleEndian bytes (buffer + 24#64) 4 &&& 0xf000#32
    match fs.contents (fs.opens o).file with
    | .regular data => kind == 0x8000#32 && (readLittleEndian bytes (buffer + 48#64) 8).toInt == (data.length : Int)
    | .stream .. => kind != 0x8000#32
    | .pipe .. => kind == 0x1000#32

def readPath (memory : Memory) (pointer : BitVec 64) : Path :=
  (readSlice memory pointer 4096).takeWhile (· != 0)

-- Successful writes make progress on nonempty buffers.
private def writeCount (fs : FileSystem) (fd : BitVec 32) (count : Nat) (returned : BitVec 64) : Bool :=
  returned.toNat ≤ count && returned ≤ 0x7ffff000#64 && (count == 0 || returned != 0#64) &&
    decide (fs.isPipe fd = true → returned.toNat = count)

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
private def Internal.arrayAt (bytes : Array (Fin 256)) (base : BitVec 64) (rest : Memory) : Memory :=
  fun address => bytes[(address - base).toNat]?.getD (rest address)

-- Build the readv buffers once. Compiling storeSlices directly rebuilds them on every byte lookup.
@[macro_inline] private def storeArrays (memory : Memory) (bytes : List (Fin 256))
    (slices : List (BitVec 64 × Nat)) : Memory :=
  (slices.foldl (fun (mem, data) (buffer, length) =>
    (mem.storeBytes buffer length (Internal.arrayAt (data.take length).toArray buffer mem), data.drop length))
    (memory, bytes)).1

@[local csimp] private theorem storeSlices_eq_storeArrays : storeSlices = storeArrays := by
  have same (data : List (Fin 256)) (buffer : BitVec 64) (mem : Memory) :
      bytesAt data buffer mem = Internal.arrayAt data.toArray buffer mem := by
    funext address
    simp [Internal.arrayAt, bytesAt]
  funext memory bytes slices
  induction slices generalizing memory bytes with
  | nil => rfl
  | cons slice rest ih => rw [storeSlices, ih, same]; rfl

private def readCount (available count : Nat) (returned : BitVec 64) (limit := 0x7ffff000#64) : Bool :=
  (returned.toNat ≤ count && returned ≤ limit && returned.toNat ≤ available &&
    (count == 0 || available == 0 || returned != 0#64))

def mmapFits (size : Nat) (offset base : BitVec 64) : Bool :=
  0 < size && (offset &&& 4095#64) == 0#64 && 4096 ≤ base.toNat && base.toNat % 4096 == 0 &&
    base.toNat + size ≤ 0x7ffffffff000

def MachineState.writeRegister (state : MachineState) (register : Reg) (value : BitVec 64) : MachineState :=
  { state with registers := fun otherRegister =>
      if otherRegister = register then value else state.registers otherRegister }

private def next (nextAddress : BitVec 64) (state : MachineState) : MachineState :=
  { state with status := .running nextAddress }
@[irreducible] def Address.evaluate : Address → (Reg → BitVec 64) → BitVec 64
  | { base, index, scale, displacement, fs }, registers =>
    (if fs then registers .fsBase else 0) + (base.elim 0 registers +
      index.elim 0 (registers · * BitVec.ofNat 64 scale.value) + BitVec.ofInt 64 displacement)

def MachineState.writeMemory (state : MachineState) (address : BitVec 64) (width : Width)
    (value : BitVec n) : MachineState :=
  { state with memory := state.memory.storeBytes address width.bytes (littleEndianAt value address) }

@[irreducible] def MachineState.readOperand (state : MachineState) (width : Width) : Operand → BitVec width.bits
  | .register register => (state.registers register).setWidth width.bits
  | .highByte register => (state.registers register >>> 8).setWidth width.bits
  | .memory address => (readLittleEndian state.memory (address.evaluate state.registers) width.bytes).setWidth width.bits
  | .immediate value => BitVec.ofInt width.bits value

-- Byte and word writes keep the rest of the register. A dword write clears the upper half.
@[irreducible] def MachineState.writeOperand (state : MachineState) (width : Width) (operand : Operand)
    (value : BitVec width.bits) : MachineState :=
  match operand with
  | .register register => state.writeRegister register (match width with
    | .byte => state.registers register &&& ~~~255#64 ||| value.setWidth 64
    | .word => state.registers register &&& ~~~65535#64 ||| value.setWidth 64
    | .dword | .qword => value.setWidth 64)
  | .highByte register => state.writeRegister register
      (state.registers register &&& ~~~(255#64 <<< 8) ||| value.setWidth 64 <<< 8)
  | .memory address => state.writeMemory (address.evaluate state.registers) width value
  | .immediate _ => state

@[irreducible] def MachineState.canRead (state : MachineState) (width : Width) : Operand → Bool
  | .memory address => permits state.kernel Access.readable (address.evaluate state.registers) width.bytes
  | .register _ | .highByte _ | .immediate _ => true

@[irreducible] def MachineState.canWrite (state : MachineState) (width : Width) : Operand → Bool
  | .memory address => permits state.kernel Access.writable (address.evaluate state.registers) width.bytes
  | .register _ | .highByte _ => true
  | .immediate _ => false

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

private def MachineState.binary (state : MachineState) (operation : BinaryOp) (width : Width)
    (destination source : Operand) (nextAddress : BitVec 64) : MachineState :=
  if state.canRead width destination && state.canRead width source &&
      (!operation.writes || state.canWrite width destination) then
    let left := state.readOperand width destination
    let right := state.readOperand width source
    let result := operation.result left right state.carryFlag
    let updated := if operation.writes then state.writeOperand width destination result else state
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
    let value := ((state.registers source).setWidth 32).setWidth 128
    next nextAddress { state with xmmRegisters := fun register =>
      if register = destination then value else state.xmmRegisters register }
  | .xmm operation destination source =>
    let value := operation.result (state.xmmRegisters destination) (state.xmmRegisters source)
    next nextAddress { state with xmmRegisters := fun register =>
      if register = destination then value else state.xmmRegisters register }
  | .loadXmm aligned destination source =>
    let address := source.evaluate state.registers
    if aligned && address.toNat % 16 != 0 then { state with status := .fault }
    else if permits state.kernel Access.readable address Internal.xmmBytes then
      let value := readLittleEndian state.memory address Internal.xmmBytes
      next nextAddress { state with
        xmmRegisters := fun register => if register = destination then value else state.xmmRegisters register }
    else { state with status := .fault }
  | .storeXmm aligned destination source =>
    let address := destination.evaluate state.registers
    if aligned && address.toNat % 16 != 0 then { state with status := .fault }
    else if permits state.kernel Access.writable address Internal.xmmBytes then
      let value := state.xmmRegisters source
      next nextAddress { state with memory := state.memory.storeBytes address Internal.xmmBytes (littleEndianAt value address) }
    else { state with status := .fault }
  | .binary operation width destination source => state.binary operation width destination source nextAddress
  | .shift operation width destination count =>
    if state.canRead width destination && state.canWrite width destination && state.canRead .byte count then
      let count := (state.readOperand .byte count).toNat % if width == .qword then 64 else 32
      let value := state.readOperand width destination
      let result : BitVec width.bits := match operation with
        | .shl => BitVec.shiftLeft value count
        | .shr => BitVec.ushiftRight value count
        | .sar => value.sshiftRight count
      -- Even a zero-count r32 shift clears the upper half of its parent register.
      let updated := state.writeOperand width destination result
      if count == 0 then next nextAddress updated else
        next nextAddress { updated with
          -- For counts at least as large as the width, only SAR has a defined carry.
          carryFlag := match operation with
            | .shl => if count < width.bits then value.getLsbD (width.bits - count) else choice.carryFlag
            | .shr => if count < width.bits then value.getLsbD (count - 1) else choice.carryFlag
            | .sar => value.getLsbD (min (count - 1) (width.bits - 1))
          zeroFlag := result == 0#width.bits
          signFlag := result.msb
          overflowFlag := if count == 1 then
              match operation with | .shl => result.msb != value.msb | .shr => value.msb | .sar => false
            else choice.overflowFlag }
    else { state with status := .fault }
  | .rotate operation width destination count =>
    if state.canRead width destination && state.canWrite width destination && state.canRead .byte count then
      let count := (state.readOperand .byte count).toNat % if width == .qword then 64 else 32
      let value := state.readOperand width destination
      let result : BitVec width.bits := match operation with
        | .rol => value.rotateLeft count
        | .ror => value.rotateRight count
      let updated := state.writeOperand width destination result
      if count == 0 then next nextAddress updated else
        let carry := match operation with | .rol => result.getLsbD 0 | .ror => result.msb
        next nextAddress { updated with
          carryFlag := carry
          overflowFlag := if count == 1 then
              match operation with | .rol => result.msb != carry | .ror => result.msb != result.getMsbD 1
            else choice.overflowFlag }
    else { state with status := .fault }
  | .imul width destination source immediate =>
    if state.canRead width source then
      let sourceValue := state.readOperand width source
      let multiplier := match immediate with
        | none => state.readOperand width (.register destination)
        | some value => BitVec.ofInt width.bits value
      let product := sourceValue.toInt * multiplier.toInt
      let result := sourceValue * multiplier
      next nextAddress { state.writeOperand width (.register destination) result with
        carryFlag := result.toInt != product
        overflowFlag := result.toInt != product
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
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
  | .cqo => next nextAddress (state.writeRegister .rdx ((state.registers .rax).sshiftRight 63))
  -- The quotient fits exactly when the high half is below the divisor. This also rules out division by zero.
  | .div width source =>
    let high := ((state.registers .rdx).setWidth width.bits).toNat
    let divisor := (state.readOperand width source).toNat
    if state.canRead width source && high < divisor then
      let dividend := high * 2^width.bits + ((state.registers .rax).setWidth width.bits).toNat
      next nextAddress { (state.writeRegister .rax (BitVec.ofNat 64 (dividend / divisor))).writeRegister .rdx
          (BitVec.ofNat 64 (dividend % divisor)) with
        carryFlag := choice.carryFlag
        overflowFlag := choice.overflowFlag
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  | .idiv width source =>
    let high := (state.registers .rdx).setWidth width.bits
    let low := (state.registers .rax).setWidth width.bits
    let dividend := (high.append low).toInt
    let divisor := (state.readOperand width source).toInt
    let quotient := dividend.tdiv divisor
    let result := BitVec.ofInt width.bits quotient
    if state.canRead width source && divisor != 0 && result.toInt == quotient then
      let remainder := BitVec.ofInt width.bits (dividend.tmod divisor)
      next nextAddress { (state.writeRegister .rax (result.setWidth 64)).writeRegister .rdx
          (remainder.setWidth 64) with
        carryFlag := choice.carryFlag
        overflowFlag := choice.overflowFlag
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  | .tzcnt width destination source =>
    if state.canRead width source then
      let value := state.readOperand width source
      let result := value.ctz
      next nextAddress { state.writeOperand width (.register destination) result with
        carryFlag := value == 0#width.bits
        zeroFlag := result == 0#width.bits
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- Follow AMD for BSR on zero. Even a 32-bit destination keeps all 64 bits.
  | .bsr width destination source =>
    if state.canRead width source then
      let value := state.readOperand width source
      let updated := if value == 0#width.bits then state
        else state.writeOperand width (.register destination) (BitVec.ofNat width.bits (width.bits - 1 - value.clz.toNat))
      next nextAddress { updated with
        zeroFlag := value == 0#width.bits
        carryFlag := choice.carryFlag
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  | .bt width base index =>
    if state.canRead width index then
      let value := state.readOperand width (.register base)
      next nextAddress { state with
        carryFlag := value.getLsbD ((state.readOperand width index).toNat % width.bits)
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- CMPXCHG writes a memory destination even when the comparison fails.
  | .cmpxchg width destination source =>
    if state.canRead width destination && state.canWrite width destination && state.canRead width source then
      let accumulator := state.readOperand width (.register .rax)
      let value := state.readOperand width destination
      let updated := if accumulator == value then state.writeOperand width destination (state.readOperand width source)
        else state.writeOperand width (.register .rax) value
      next nextAddress { updated with
        zeroFlag := accumulator == value
        carryFlag := accumulator < value
        overflowFlag := accumulator.ssubOverflow value
        signFlag := (accumulator - value).msb }
    else { state with status := .fault }
  | .lea width destination address =>
    next nextAddress (state.writeOperand width (.register destination)
      ((address.evaluate state.registers).setWidth width.bits))
  | .movzx destination size source =>
    if state.canRead size source then
      next nextAddress (state.writeRegister destination ((state.readOperand size source).setWidth 64))
    else { state with status := .fault }
  | .movsx width destination size source =>
    if state.canRead size source then
      next nextAddress (state.writeOperand width (.register destination)
        ((state.readOperand size source).signExtend width.bits))
    else { state with status := .fault }
  | .mov width destination source =>
    if state.canRead width source && state.canWrite width destination then
      next nextAddress (state.writeOperand width destination (state.readOperand width source))
    else { state with status := .fault }
  | .not width destination =>
    if state.canRead width destination && state.canWrite width destination then
      next nextAddress (state.writeOperand width destination (~~~state.readOperand width destination))
    else { state with status := .fault }
  | .neg width destination =>
    if state.canRead width destination && state.canWrite width destination then
      let value := state.readOperand width destination
      let result := 0#width.bits - value
      next nextAddress { state.writeOperand width destination result with
        zeroFlag := result == 0#width.bits, signFlag := result.msb, carryFlag := 0#width.bits < value,
        overflowFlag := (0#width.bits).ssubOverflow value }
    else { state with status := .fault }
  | .inc width destination =>
    if state.canRead width destination && state.canWrite width destination then
      let value := state.readOperand width destination
      let result := value + 1#width.bits
      next nextAddress { state.writeOperand width destination result with
        zeroFlag := result == 0#width.bits, signFlag := result.msb, overflowFlag := value.saddOverflow 1#width.bits }
    else { state with status := .fault }
  | .dec width destination =>
    if state.canRead width destination && state.canWrite width destination then
      let value := state.readOperand width destination
      let result := value - 1#width.bits
      next nextAddress { state.writeOperand width destination result with
        zeroFlag := result == 0#width.bits, signFlag := result.msb, overflowFlag := value.ssubOverflow 1#width.bits }
    else { state with status := .fault }
  | .jmp target =>
    if state.canRead .qword target then
      { state with status := .running (state.readOperand .qword target) }
    else { state with status := .fault }
  | .jcc condition target =>
    if condition.holds state then { state with status := .running target } else next nextAddress state
  | .setcc condition destination =>
    if state.canWrite .byte destination then
      next nextAddress (state.writeOperand .byte destination (if condition.holds state then 1 else 0))
    else { state with status := .fault }
  | .cmovcc condition width destination source =>
    -- Memory sources are read even when the condition is false. Writing the old
    -- destination through its operand also clears the upper half of r32.
    if state.canRead width source then
      let value := if condition.holds state then state.readOperand width source
        else state.readOperand width (.register destination)
      next nextAddress (state.writeOperand width (.register destination) value)
    else { state with status := .fault }
  | .push source =>
    let pointer := state.registers .rsp - 8#64
    if state.canRead .qword source && permits state.kernel Access.writable pointer 8 then
      -- PUSH RSP stores the original pointer.
      next nextAddress ((state.writeMemory pointer .qword (state.readOperand .qword source)).writeRegister .rsp pointer)
    else { state with status := .fault }
  | .pop destination =>
    let address := state.registers .rsp
    if permits state.kernel Access.readable address 8 then
      -- POP RSP overwrites the incremented pointer.
      let result := (state.writeRegister .rsp (state.registers .rsp + 8#64)).writeRegister destination
        (readLittleEndian state.memory address 8)
      next nextAddress result
    else { state with status := .fault }
  | .call target =>
    let pointer := state.registers .rsp - 8#64
    if state.canRead .qword target then
      if permits state.kernel Access.writable pointer 8 then
        -- CALL [rsp-8] reads the target before the push overwrites it.
        { (state.writeMemory pointer .qword nextAddress).writeRegister .rsp pointer with
          status := .running (state.readOperand .qword target) }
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
  -- Assume DF is clear. Each REP step executes at most one element, as observed by single-stepping.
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
    let finish (value : BitVec 64) := next nextAddress
      (((state.writeRegister .rax value).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
    let descriptor := (state.registers .rdi).setWidth 32
    let ebadf := 0xfffffffffffffff7#64
    -- exit_group
    if state.registers .rax == 231#64 then { state with status := .exited ((state.registers .rdi).setWidth 8) }
    -- write faults on inaccessible buffers, even when Linux could return a short count.
    else if state.registers .rax == 1#64 then
      let buffer := state.registers .rsi
      let count := state.registers .rdx
      if !state.files.writable descriptor then
        finish ebadf
      else if !state.files.writeReady descriptor count.toNat then { state with status := .fault }
      else if permits state.kernel Access.readable buffer count.toNat then
        if writeCount state.files descriptor count.toNat choice.returned then
          { finish choice.returned with
            files := state.files.put descriptor (readSlice state.memory buffer choice.returned.toNat) }
        else finish choice.error
      else { state with status := .fault }
    -- read
    else if state.registers .rax == 0#64 then
      let buffer := state.registers .rsi
      let count := state.registers .rdx
      if !state.files.readable descriptor then
        finish ebadf
      else if !state.files.readReady descriptor count.toNat then { state with status := .fault }
      else if permits state.kernel Access.writable buffer count.toNat then
        let unread := state.files.unread descriptor
        if readCount unread.length count.toNat choice.returned then
          let bytes := unread.take choice.returned.toNat
          { finish choice.returned with
            memory := state.memory.storeBytes buffer count.toNat (Internal.arrayAt bytes.toArray buffer state.memory)
            files := state.files.consume descriptor choice.returned.toNat }
        else finish choice.error
      else { state with status := .fault }
    -- mmap accepts private anonymous mappings (0x22) with optional MAP_FIXED (0x32).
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
            let returned := choice.returned
            if mmapFits size offset returned &&
                if fixed then returned == base else permits state.kernel (· == .unmapped) returned size then
              { finish returned with
                memory := state.memory.storeBytes returned size (fun _ => 0)
                kernel := state.kernel.setAccess returned size access }
            else
              { finish choice.error with
                kernel := if fixed && (mmapFits size offset base && choice.lost) then
                    state.kernel.setAccess base size .unmapped
                  else state.kernel }
        else { state with status := .fault }
      | none => { state with status := .fault }
    -- Restrict mprotect to one page. Linux can partially apply it before reporting an error.
    else if state.registers .rax == 10#64 then
      match Access.ofProtection (state.registers .rdx) with
      | some access =>
        let base := state.registers .rdi
        let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
        if base.toNat % 4096 != 0 then
          finish choice.error
        else if size == 0 then
          finish 0#64
        else if size == 4096 &&
            permits state.kernel (fun access => access.mapped && !access.executable) base 4096 then
          if choice.returned == 0#64 then
            { finish 0#64 with
              kernel := state.kernel.setAccess base 4096 access }
          else finish choice.error
        else { state with status := .fault }
      | none => { state with status := .fault }
    -- munmap
    else if state.registers .rax == 11#64 then
      let base := state.registers .rdi
      let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
      if base.toNat % 4096 != 0 || size == 0 || base.toNat + size > 0x7ffffffff000 then
        finish choice.error
      else if permits state.kernel (fun access => !access.executable) base size then
        if choice.returned == 0#64 then
          { finish 0#64 with
            kernel := state.kernel.setAccess base size .unmapped }
        else finish choice.error
      else { state with status := .fault }
    -- mremap can only grow a mapping, in place or by moving it to free pages.
    -- The new pages are zero only for mmap, brk and stack memory. A loaded segment would expose more of its file.
    else if state.registers .rax == 25#64 then
      let base := state.registers .rdi
      let oldSize := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
      let size := ((state.registers .rdx).toNat + 4095) / 4096 * 4096
      let tail := base + BitVec.ofNat 64 oldSize
      let returned := choice.returned
      if state.registers .r10 == 1#64 && base.toNat % 4096 == 0 && 0 < oldSize && oldSize < size &&
          permits state.kernel (· == .readWrite) base oldSize then
        if returned == base && mmapFits size 0#64 base && permits state.kernel (· == .unmapped) tail (size - oldSize) then
          { finish base with
            memory := state.memory.storeBytes tail (size - oldSize) (fun _ => 0)
            kernel := state.kernel.setAccess tail (size - oldSize) .readWrite }
        else if mmapFits size 0#64 returned && permits state.kernel (· == .unmapped) returned size then
          let bytes := (readSlice state.memory base oldSize).toArray
          { finish returned with
            memory := state.memory.storeBytes returned size (Internal.arrayAt bytes returned (fun _ => 0))
            kernel := (state.kernel.setAccess returned size .readWrite).setAccess base oldSize .unmapped }
        else finish choice.error
      else { state with status := .fault }
    -- brk can zero released pages because they remain inaccessible until remapped.
    else if state.registers .rax == 12#64 then
      let target := state.registers .rdi
      let current := state.kernel.programBreak
      let oldPage := (current.toNat + 4095) / 4096 * 4096
      let newPage := (target.toNat + 4095) / 4096 * 4096
      let grows := oldPage ≤ newPage
      let base := BitVec.ofNat 64 (min oldPage newPage)
      let size := max oldPage newPage - min oldPage newPage
      if state.kernel.breakStart ≤ target && newPage ≤ 0x7ffffffff000 && choice.returned == target &&
          if grows then permits state.kernel (· == .unmapped) base size
          else oldPage ≤ 0x7ffffffff000 && permits state.kernel (fun access => !access.executable) base size then
        { finish target with
          memory := state.memory.storeBytes base size (fun _ => 0)
          kernel := (state.kernel.setBreak target).setAccess base size (if grows then .readWrite else .unmapped) }
      else finish current
    -- arch_prctl supports only ARCH_SET_FS.
    else if state.registers .rax == 158#64 then
      if state.registers .rdi == 0x1002#64 && state.registers .rsi < 0x7ffffffff000#64 then
        (finish 0#64).writeRegister .fsBase (state.registers .rsi)
      else { state with status := .fault }
    -- set_tid_address omits exit-time clearing.
    else if state.registers .rax == 218#64 then
      finish state.kernel.tid
    -- ioctl supports only TIOCGWINSZ.
    else if state.registers .rax == 16#64 then
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if (state.registers .rsi).setWidth 32 == 0x5413#32 &&
          permits state.kernel Access.writable (state.registers .rdx) 8 then
        if choice.returned == 0#64 then
          { finish 0#64 with
            memory := state.memory.storeBytes (state.registers .rdx) 8 choice.bytes }
        else finish choice.error
      else { state with status := .fault }
    -- writev and readv can fail while importing the vector, before the access mode check.
    else if state.registers .rax == 20#64 then
      let iov := state.registers .rsi
      let count := (state.registers .rdx).toNat
      let slices := iovecs state.memory iov count
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if count ≤ 1024 && permits state.kernel Access.readable iov (16 * count) &&
          slices.all fun slice => permits state.kernel Access.readable slice.1 slice.2 then
        let total := (slices.map Prod.snd).sum
        if !state.files.writeReady descriptor total then { state with status := .fault }
        else if state.files.writable descriptor && writeCount state.files descriptor total choice.returned then
          { finish choice.returned with
            files := state.files.put descriptor (readSlices state.memory slices choice.returned.toNat) }
        else finish choice.error
      else { state with status := .fault }
    -- readv
    else if state.registers .rax == 19#64 then
      let iov := state.registers .rsi
      let count := (state.registers .rdx).toNat
      let slices := iovecs state.memory iov count
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if count ≤ 1024 && permits state.kernel Access.readable iov (16 * count) &&
          slices.all fun slice => permits state.kernel Access.writable slice.1 slice.2 then
        let total := (slices.map Prod.snd).sum
        let unread := state.files.unread descriptor
        if !state.files.readReady descriptor total then { state with status := .fault }
        else if state.files.readable descriptor && readCount unread.length total choice.returned then
          let bytes := unread.take choice.returned.toNat
          { finish choice.returned with
            memory := storeSlices state.memory bytes slices
            files := state.files.consume descriptor choice.returned.toNat }
        else finish choice.error
      else { state with status := .fault }
    -- lseek
    else if state.registers .rax == 8#64 then
      let whence := (state.registers .rdx).setWidth 32
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if whence ≤ 2#32 then
        let position := choice.returned.toNat
        if state.files.seeks descriptor (state.registers .rsi).toInt whence position then
          { finish choice.returned with
            files := if state.files.isRegular descriptor then state.files.setPosition descriptor position else state.files }
        else finish choice.error
      else { state with status := .fault }
    -- sched_getaffinity must allow at least one CPU for the running thread.
    else if state.registers .rax == 204#64 then
      let size := (state.registers .rsi).toNat
      let mask := state.registers .rdx
      if state.registers .rdi == 0#64 && permits state.kernel Access.writable mask size then
        let written := (readSlice choice.bytes mask size).take choice.returned.toNat
        if choice.returned.toNat ≤ size && written.any (· != 0) then
          { finish choice.returned with
            memory := state.memory.storeBytes mask size (bytesAt written mask state.memory) }
        else
          finish choice.error
      else { state with status := .fault }
    -- close releases the descriptor even on a late I/O error.
    else if state.registers .rax == 3#64 then
      let returned := if (state.files.descriptors descriptor).isNone then ebadf
        else if choice.returned == 0#64 then 0#64 else choice.errorExceptEBADF
      { finish returned with files := state.files.close descriptor }
    else if state.registers .rax == 2#64 then
      let pointer := state.registers .rdi
      let flags := (state.registers .rsi).setWidth 32
      let path := readPath state.memory pointer
      if (flags = 0#32 ∨ flags = 0x8000#32 ∨ openForOutput flags = true) ∧
          permits state.kernel Access.readable pointer (min (path.length + 1) 4096) = true then
        match state.files.openId path (openForOutput flags) with
        | none => finish choice.error
        | some _ =>
          let fd := choice.returned.setWidth 32
          if path ≠ [] ∧ path.length < 4096 ∧
              choice.returned < 0x80000000#64 ∧ state.files.descriptors fd = none ∧
              ∀ i < fd.toNat, state.files.descriptors (BitVec.ofNat 32 i) ≠ none then
            { finish choice.returned with
              files := if openForOutput flags then
                state.files.openOutput fd path ((flags &&& appendFlag) != 0#32)
                else state.files.openFile fd path }
          else finish choice.error
      else { state with status := .fault }
    else if state.registers .rax == 5#64 then
      let buffer := state.registers .rsi
      if state.files.descriptors descriptor = none then
        finish ebadf
      else if permits state.kernel Access.writable buffer 144 then
        if choice.returned == 0#64 && state.files.matchesStat descriptor buffer choice.bytes then
          { finish 0#64 with memory := state.memory.storeBytes buffer 144 choice.bytes }
        else finish choice.errorExceptEBADF
      else { state with status := .fault }
    else if state.registers .rax == 22#64 then
      let buffer := state.registers .rdi
      let reader := readLittleEndian choice.bytes buffer 4
      let writer := readLittleEndian choice.bytes (buffer + 4#64) 4
      if permits state.kernel Access.writable buffer 8 then
        if choice.returned == 0#64 && reader < 0x80000000#32 && writer < 0x80000000#32 &&
            reader != writer && (state.files.descriptors reader).isNone && (state.files.descriptors writer).isNone then
          { finish 0#64 with
            memory := state.memory.storeBytes buffer 8 (littleEndianAt (writer ++ reader) buffer)
            files := state.files.newPipe reader writer }
        else finish choice.error
      else { state with status := .fault }
    else if state.registers .rax == 72#64 then
      let command := (state.registers .rsi).setWidth 32
      let arg := (state.registers .rdx).setWidth 32
      if command = 1#32 ∨ command = 3#32 ∨ command = 1031#32 ∨ command = 1032#32 then
        if state.files.descriptors descriptor = none then finish ebadf
        else if state.files.matchesFcntl descriptor command arg choice.returned then finish choice.returned
        else finish (if command = 1031#32 ∨ command = 1032#32 then choice.error else choice.errorExceptEBADF)
      else { state with status := .fault }
    else if state.registers .rax == 275#64 then
      let target := (state.registers .rdx).setWidth 32
      let count := (state.registers .r8).toNat
      if state.registers .rsi = 0#64 ∧ state.registers .r10 = 0#64 ∧ (state.registers .r9).setWidth 32 = 0#32 ∧
          (count == 0 || state.files.isPipe descriptor || state.files.isPipe target) ∧
          state.files.readReady descriptor count ∧ state.files.writeReady target count (splice := true) then
        let unread := state.files.unread descriptor
        if count != 0 && state.files.readable descriptor && state.files.writable target && state.files.appending target then
          finish (-22#64)
        else if (count == 0 || (state.files.readable descriptor && state.files.writable target)) &&
            readCount unread.length count choice.returned then
          let n := choice.returned.toNat
          { finish choice.returned with files := (state.files.consume descriptor n).put target (unread.take n) }
        else finish choice.error
      else { state with status := .fault }
    else if state.registers .rax == 326#64 then
      let target := (state.registers .rdx).setWidth 32
      let count := (state.registers .r8).toNat
      if state.registers .rsi = 0#64 ∧ state.registers .r10 = 0#64 ∧ (state.registers .r9).setWidth 32 = 0#32 ∧
          state.files.distinctRegular descriptor target then
        let unread := state.files.unread descriptor
        if state.files.appending target then finish ebadf
        else if state.files.readable descriptor && state.files.writable target &&
            readCount unread.length count choice.returned 0x7fffffffffffffff#64 then
          let n := choice.returned.toNat
          { finish choice.returned with files := (state.files.consume descriptor n).put target (unread.take n) }
        else finish choice.error
      else { state with status := .fault }
    -- fadvise64
    else if state.registers .rax == 221#64 then
      if state.files.descriptors descriptor = none then finish ebadf
      else if choice.returned = 0#64 ∧ 0 ≤ (state.registers .rdx).toInt ∧
          (state.registers .r10).setWidth 32 ≤ 5#32 then finish 0#64
      else finish choice.errorExceptEBADF
    -- clock_gettime supports CLOCK_REALTIME through CLOCK_BOOTTIME.
    else if state.registers .rax == 228#64 then
      let time := state.registers .rsi
      if (state.registers .rdi).setWidth 32 ≤ 7#32 && permits state.kernel Access.writable time 16 then
        let bytes := if (readLittleEndian choice.bytes (time + 8#64) 8).toNat < 1000000000 then choice.bytes
          else fun _ => 0
        { finish 0#64 with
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
