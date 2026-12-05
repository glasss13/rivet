module
public import Rivet
public import Json
meta import JsonDeriving

@[expose] public section
open Rivet Json

-- Addresses and exit codes travel as JSON numbers, memory contents as hex strings.
instance : FromJson (BitVec width) where
  fromJson? json := do
    let value : Nat ← fromJson? json
    unless value < 2^width do throw s!"value exceeds {width} bits"
    return BitVec.ofNat width value
instance : ToJson (BitVec width) where
  toJson value := toJson value.toNat
instance : FromJson ByteArray where
  fromJson? json := do
    let digits := (← fromJson? json : String).toUTF8
    unless digits.size % 2 == 0 do throw "odd-length hex string"
    let nibble (character : UInt8) : Except String UInt8 :=
      if 48 ≤ character && character ≤ 57 then pure (character - 48)
      else if 97 ≤ character && character ≤ 102 then pure (character - 87)
      else if 65 ≤ character && character ≤ 70 then pure (character - 55)
      else throw "invalid hex digit"
    let mut bytes := ByteArray.emptyWithCapacity (digits.size / 2)
    for index in [:digits.size / 2] do
      let high ← nibble digits[2 * index]!
      let low ← nibble digits[2 * index + 1]!
      bytes := bytes.push (16 * high + low)
    return bytes
instance : ToJson ByteArray where
  toJson bytes := toJson <| bytes.foldl (init := "") fun text byte =>
    (text.push (Nat.digitChar (byte.toNat / 16))).push (Nat.digitChar (byte.toNat % 16))

deriving instance FromJson, ToJson for Access
inductive ObservedStatus where
  | running (address : BitVec 64)
  | exited (code : BitVec 8)
  | fault
  | signal (number : Int) (address : BitVec 64)
  deriving BEq, FromJson, ToJson

def toObserved : ExecutionStatus → ObservedStatus
  | .running address => .running address
  | .exited code => .exited code
  | .fault => .fault

def ObservedStatus.toExecution : ObservedStatus → ExecutionStatus
  | .running address => .running address
  | .exited code => .exited code
  | .fault | .signal .. => .fault

instance : ToJson Segment where
  toJson segment := Json.mkObj [("vaddr", toJson segment.vaddr), ("memsz", toJson segment.memsz),
    ("offset", toJson segment.offset), ("filesz", toJson segment.filesz),
    ("writable", toJson segment.writable), ("executable", toJson segment.executable)]
deriving instance ToJson for Layout

structure Mapping where
  base : Nat
  access : Access
  bytes : ByteArray
  deriving FromJson

-- Pages whose access a step changed, and what they now hold unless unmapped.
structure Remap where
  base : Nat
  length : Nat
  access : Access
  bytes : ByteArray
  deriving BEq, FromJson, ToJson

-- A machine state as Linux and the model both report it. `writes` are the writable bytes the last
-- step changed and `remaps` the pages whose access it changed: with the mappings, that is all of
-- memory.
structure Snapshot where
  registers : Array Nat
  xmmRegisters : Array (Array Nat)
  signFlag : Bool
  zeroFlag : Bool
  carryFlag : Bool
  overflowFlag : Bool
  status : ObservedStatus
  writes : Array (Nat × Nat)
  remaps : Array Remap
  deriving BEq, FromJson, ToJson

-- The memory Linux mapped, the state it started in, the state it reached after each instruction, and
-- the bytes it gave descriptor 0 to read.
structure Request where
  mappings : Array Mapping
  start : Snapshot
  steps : Array Snapshot
  stdin : ByteArray
  deriving FromJson

-- The first step whose state the model computes differently, and whether its instruction decoded.
structure Mismatch where
  step : Nat
  model : Snapshot
  decoded : Bool
  deriving ToJson

-- The first mismatch, if any, and what the model wrote to descriptors 1 and 2 in the steps before it.
structure Outcome where
  mismatch : Option Mismatch
  stdout : List Nat
  stderr : List Nat
  deriving ToJson

def registerOrder : Array Reg := #[.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp,
  .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def xmmOrder : Array Xmm := #[.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
  .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

def snapshot (state : MachineState) (writes : Array (Nat × Nat)) (remaps : Array Remap) : Snapshot where
  registers := registerOrder.map fun register => (state.registers register).toNat
  xmmRegisters := xmmOrder.map fun register =>
    (Array.range 4).map fun index => (state.xmmRegisters register).toNat / 2^(32*index) % 2^32
  signFlag := state.signFlag
  zeroFlag := state.zeroFlag
  carryFlag := state.carryFlag
  overflowFlag := state.overflowFlag
  status := toObserved state.status
  writes
  remaps

@[inline] def Mapping.holds (mapping : Mapping) (address : BitVec 64) : Bool :=
  mapping.base ≤ address.toNat && address.toNat < mapping.base + mapping.bytes.size

def machine (mappings : Array Mapping) (observed : Snapshot) (files : BitVec 32 → File) : MachineState where
  registers register := BitVec.ofNat 64 observed.registers[registerOrder.toList.idxOf register]!
  xmmRegisters register := BitVec.ofNat 128
    (observed.xmmRegisters[xmmOrder.toList.idxOf register]!.foldr (fun word value => word + 2^32 * value) 0)
  signFlag := observed.signFlag
  zeroFlag := observed.zeroFlag
  carryFlag := observed.carryFlag
  overflowFlag := observed.overflowFlag
  -- Not zero, so a model that forgets to zero what `mmap` maps cannot agree with Linux by chance.
  memory address := mappings.foldl (init := Fin.ofNat 256 0xa5) fun byte mapping =>
    if mapping.holds address then Fin.ofNat 256 mapping.bytes[address.toNat - mapping.base]!.toNat else byte
  kernel := ⟨fun address => mappings.foldl (init := .unmapped) fun access mapping =>
    if mapping.holds address then mapping.access else access⟩
  files
  status := observed.status.toExecution

inductive DecodeOutcome where
  | ok
  | noExec
  | rejected
  deriving BEq

def decodeOutcome (code : Code) (address : BitVec 64) : DecodeOutcome :=
  let rec read : Nat → Nat → DecodeState → DecodeOutcome
    | 0, _, _ => .rejected
    | fuel+1, offset, state =>
      match code (address + BitVec.ofNat 64 offset) with
      | none => .noExec
      | some byte =>
        match feed state byte with
        | .reject => .rejected
        | .done _ => .ok
        | .more next => read fuel (offset + 1) next
  read 15 0 (.opcode {})

-- Every writable byte is read back after every step, so a stray write cannot hide; holding the
-- result as bytes again keeps a long run from stacking one closure per store.
def settle (mappings : Array Mapping) (memory : Memory) : Array Mapping × Array (Nat × Nat) := Id.run do
  let mut settled := #[]
  let mut writes := #[]
  for mapping in mappings do
    let mut bytes := mapping.bytes
    if mapping.access == .readWrite then
      for offset in [:bytes.size] do
        -- `BitVec.ofNat 64` would compute `2^64` afresh for each byte.
        let byte := (memory (UInt64.ofNat (mapping.base + offset)).toBitVec).val.toUInt8
        if byte != bytes[offset]! then
          writes := writes.push (mapping.base + offset, byte.toNat)
          bytes := bytes.set! offset byte
    settled := settled.push { mapping with bytes }
  return (settled, writes)

-- The pages a mapping syscall at `current` could have changed to reach `next`, and the page on
-- either side of each run of them.
def touched (mappings : Array Mapping) (observed : Array Remap) (current next : MachineState) :
    Array Nat :=
  let rax := current.registers .rax
  let returned := next.registers .rax
  let base := (current.registers .rdi).toNat
  let size := ((current.registers .rsi).toNat + 4095) / 4096 * 4096
  let target :=
    if next.status == .fault then #[]
    else if rax == 9#64 && returned < 0xfffffffffffff001#64 then #[(returned.toNat, size)]
    else if rax == 10#64 && returned == 0#64 && size == 4096 then #[(base, size)]
    -- `munmap` may succeed over any amount of unmapped space; the mapped pages are in `mappings`.
    else if rax == 11#64 && returned == 0#64 then #[(base, 0), (base + size, 0)]
    else #[]
  let ranges := mappings.map (fun mapping => (mapping.base, mapping.bytes.size)) ++
    observed.map (fun remap => (remap.base, remap.length)) ++ target
  let pages := ranges.flatMap fun (base, length) =>
    #[base - 4096, base + length] ++ (Array.range (length / 4096)).map (base + 4096 * ·)
  (pages.qsort (· < ·)).eraseReps

-- The runs of bytes among `pages` whose access in `state` is not what `mappings` gave them, with
-- what `state` holds there unless unmapped.
def remaps (mappings : Array Mapping) (pages : Array Nat) (state : MachineState) : Array Remap := Id.run do
  let mut remaps : Array Remap := #[]
  for page in pages do
    let old := mappings.foldl (init := Access.unmapped) fun access mapping =>
      if mapping.base ≤ page && page < mapping.base + mapping.bytes.size then mapping.access else access
    for offset in [:4096] do
      let address := page + offset
      let access := state.kernel.access (UInt64.ofNat address).toBitVec
      if access == old then continue
      if remaps.back?.any fun last => last.base + last.length == address && last.access == access then
        remaps := remaps.modify (remaps.size - 1) fun last => { last with length := last.length + 1 }
      else
        remaps := remaps.push { base := address, length := 1, access, bytes := .empty }
  return remaps.map fun remap =>
    if remap.access == .unmapped then remap
    else { remap with bytes := ⟨(Array.range remap.length).map fun offset =>
      (state.memory (UInt64.ofNat (remap.base + offset)).toBitVec).val.toUInt8⟩ }

def settleAll (mappings : Array Mapping) (memory : Memory) : Array (Nat × Nat) := Id.run do
  let mut writes := #[]
  for mapping in mappings do
    for offset in [:mapping.bytes.size] do
      let byte := (memory (UInt64.ofNat (mapping.base + offset)).toBitVec).val.toUInt8
      if byte != mapping.bytes[offset]! then
        writes := writes.push (mapping.base + offset, byte.toNat)
  return writes

def subtract (mappings : Array Mapping) (remaps : Array Remap) : Array Mapping :=
  remaps.foldl (init := mappings) fun kept remap =>
    kept.flatMap fun mapping =>
      let finish := remap.base + remap.length
      #[{ mapping with bytes := mapping.bytes.extract 0 (remap.base - mapping.base) },
        { mapping with base := max finish mapping.base
                       bytes := mapping.bytes.extract (finish - mapping.base) mapping.bytes.size }]
      |>.filter (·.bytes.size > 0)

def merge (kept : Array Mapping) (remaps : Array Remap) : Array Mapping :=
  let added := (remaps.filter (·.access != .unmapped)).map fun remap =>
    { base := remap.base, access := remap.access, bytes := remap.bytes : Mapping }
  ((kept ++ added).qsort (·.base < ·.base)).foldl (init := #[]) fun merged mapping =>
    if merged.back?.any fun last =>
        last.base + last.bytes.size == mapping.base && last.access == mapping.access then
      merged.modify (merged.size - 1) fun last => { last with bytes := last.bytes ++ mapping.bytes }
    else merged.push mapping

def evaluate (request : Request) : Outcome := Id.run do
  let mut mappings := request.mappings
  let stdin : List (Fin 256) := request.stdin.toList.map fun byte => Fin.ofNat 256 byte.toNat
  let mut current := machine mappings request.start fun descriptor =>
    if descriptor == 0#32 then ⟨stdin, []⟩ else ⟨[], []⟩
  let mut mismatch := none
  for observed in request.steps, index in [1:request.steps.size + 1] do
    let outcome := match current.status with
      | .running address => decodeOutcome current.code address
      | _ => .ok
    -- Linux's values stand in for what the instruction leaves undefined.
    let linux (register : Reg) := BitVec.ofNat 64 observed.registers[registerOrder.toList.idxOf register]!
    let next := step current ⟨observed.signFlag, observed.zeroFlag, observed.overflowFlag,
      linux .rcx, linux .r11, linux .rax⟩
    let mapping := !observed.remaps.isEmpty || match current.status with
      | .running address => current.code address == some 0x0f && current.code (address + 1) == some 0x05 &&
          [9#64, 10#64, 11#64].contains (current.registers .rax)
      | _ => false
    let (settled, writes, changed) :=
      if mapping then
        let changed := remaps mappings (touched mappings observed.remaps current next) next
        let kept := subtract mappings changed
        (kept, settleAll kept next.memory, changed)
      else
        let (settled, writes) := settle mappings next.memory
        (settled, writes, #[])
    let model := snapshot next writes changed
    if outcome == .rejected || model != observed then
      mismatch := some { step := index, model, decoded := outcome != .rejected }
      break
    mappings := if mapping then merge settled changed else settled
    current := machine mappings model next.files
  return { mismatch
           stdout := (current.files 1#32).written.map (·.val)
           stderr := (current.files 2#32).written.map (·.val) }

def layout (file : ByteArray) : Option Layout :=
  Exe.layout {
    size := file.size
    pages := (List.range ((file.size + 4095) / 4096)).map fun page =>
      (file.extract (4096 * page) (4096 * page + 4096)).data.foldr (fun byte value => byte.toNat + 256 * value) 0 }

-- With a path, the layout Lean reads from that ELF file; otherwise, a request on standard input.
def main : List String → IO Unit
  | [path] => do IO.println (toJson (layout (← IO.FS.readBinFile path))).compress
  | _ => do
    match (Json.parse (← (← IO.getStdin).getLine)).mapError toString >>= fromJson? with
    | .ok request => IO.println (toJson (evaluate request)).compress
    | .error message => throw (IO.userError message)
