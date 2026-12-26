module
public import Rivet
public import Lean.Data.Json
meta import Lean.Elab.Deriving.FromToJson

@[expose] public section
open Rivet Lean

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
    unless digits.size % 2 == 0 do throw s!"odd-length hex string ({digits.size} bytes)"
    let nibble (index : Nat) (character : UInt8) : Except String UInt8 :=
      if 48 ≤ character && character ≤ 57 then pure (character - 48)
      else if 97 ≤ character && character ≤ 102 then pure (character - 87)
      else if 65 ≤ character && character ≤ 70 then pure (character - 55)
      else throw s!"invalid hex digit at byte offset {index}"
    let mut bytes := ByteArray.emptyWithCapacity (digits.size / 2)
    for index in [:digits.size / 2] do
      let high ← nibble (2 * index) digits[2 * index]!
      let low ← nibble (2 * index + 1) digits[2 * index + 1]!
      bytes := bytes.push (16 * high + low)
    return bytes

deriving instance FromJson for Access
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

structure Snapshot where
  registers : Array Nat
  xmmRegisters : Array (Array Nat)
  signFlag : Bool
  zeroFlag : Bool
  carryFlag : Bool
  overflowFlag : Bool
  status : ObservedStatus
  writes : Array (Nat × Nat)
  deriving BEq, FromJson, ToJson

structure Inputs where
  stdin : ByteArray
  pipeStdout : Bool
  named : Array (ByteArray × Option ByteArray)
  deriving FromJson

structure Request where
  mappings : Array Mapping
  startBreak : BitVec 64
  tid : BitVec 64
  start : Snapshot
  steps : Array Snapshot
  maps : Array (Nat × Array Mapping)
  inputs : Inputs
  deriving FromJson

structure Mismatch where
  step : Nat
  model : Snapshot
  decoded : Bool
  memory : Option Nat := none
  deriving ToJson

structure Outcome where
  mismatch : Option Mismatch
  stdout : List Nat
  stderr : List Nat
  named : Array (Option (List Nat))
  deriving ToJson

def registerOrder : Array Reg := #[.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp,
  .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .fsBase]
def xmmOrder : Array Xmm := #[.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
  .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

def snapshot (state : MachineState) (writes : Array (Nat × Nat)) : Snapshot where
  registers := registerOrder.map fun register => (state.registers register).toNat
  xmmRegisters := xmmOrder.map fun register =>
    (Array.range 4).map fun index => (state.xmmRegisters register).toNat / 2^(32*index) % 2^32
  signFlag := state.signFlag
  zeroFlag := state.zeroFlag
  carryFlag := state.carryFlag
  overflowFlag := state.overflowFlag
  status := toObserved state.status
  writes

@[inline] def Mapping.holds (mapping : Mapping) (address : BitVec 64) : Bool :=
  mapping.base ≤ address.toNat && address.toNat < mapping.base + mapping.bytes.size

def machine (mappings : Array Mapping) (breakStart programBreak tid : BitVec 64) (observed : Snapshot)
    (files : FileSystem) : MachineState where
  registers register := BitVec.ofNat 64 observed.registers[registerOrder.toList.idxOf register]!
  xmmRegisters register := BitVec.ofNat 128
    (observed.xmmRegisters[xmmOrder.toList.idxOf register]!.foldr (fun word value => word + 2^32 * value) 0)
  signFlag := observed.signFlag
  zeroFlag := observed.zeroFlag
  carryFlag := observed.carryFlag
  overflowFlag := observed.overflowFlag
  -- A nonzero fill exposes missing zero-initialization in mmap.
  memory address := mappings.foldl (init := Fin.ofNat 256 0xa5) fun byte mapping =>
    if mapping.holds address then Fin.ofNat 256 mapping.bytes[address.toNat - mapping.base]!.toNat else byte
  kernel := ⟨fun address => mappings.foldl (init := .unmapped) fun access mapping =>
    if mapping.holds address then mapping.access else access, breakStart, programBreak, tid⟩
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

-- Materialize writable bytes after each step to catch stray writes and bound the chain of memory updates.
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

def differs (before after : Array Mapping) (state : MachineState) : Option Nat := Id.run do
  for m in after do
    for offset in [:m.bytes.size] do
      let address := m.base + offset
      let addr := (UInt64.ofNat address).toBitVec
      if state.kernel.access addr != m.access || (state.memory addr).val.toUInt8 != m.bytes[offset]! then
        return some address
  for m in before do
    for offset in [:m.bytes.size] do
      let address := m.base + offset
      let addr := (UInt64.ofNat address).toBitVec
      if !after.any (·.holds addr) && state.kernel.access addr != .unmapped then
        return some address
  for m in before ++ after do
    for address in #[m.base - 4096, m.base + m.bytes.size] do
      let addr := (UInt64.ofNat address).toBitVec
      if !after.any (·.holds addr) && state.kernel.access addr != .unmapped then
        return some address
  return none

def evaluate (request : Request) : Outcome := Id.run do
  let mut mappings := request.mappings
  let bytes (data : ByteArray) := data.toList.map fun byte => Fin.ofNat 256 byte.toNat
  let named := request.inputs.named.filterMap fun (name, data) => data.map fun d => (bytes name, bytes d)
  let stdio := #[bytes request.inputs.stdin, [], []]
  let contents := stdio ++ named.map Prod.snd
  let files : FileSystem := {
    nextId := contents.size
    names := fun path => (named.findIdx? (·.1 == path)).map (· + stdio.size)
    contents := fun id =>
      if id = 1 && request.inputs.pipeStdout then .stream [] [] else .regular (contents[id]?.getD [])
    descriptors := fun fd =>
      if fd < 3#32 then
        let mode : AccessMode := if fd = 0#32 then .readOnly
          else if fd = 1#32 && request.inputs.pipeStdout then .writeOnly else .readWrite
        some ⟨fd.toNat, 0, mode⟩
      else none
    name_lt := by
      intro path id h
      obtain ⟨index, eq, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Array.size_append, Array.size_map, Nat.add_comm index]
      exact Nat.add_lt_add_left (Array.findIdx?_eq_some_iff_findIdx_eq.mp eq).1 _
    descriptor_lt := by
      intro fd d h
      split at h
      · next lt =>
        cases h
        rw [Array.size_append]
        exact Nat.lt_of_lt_of_le (show fd.toNat < 3 from lt) (Nat.le_add_right stdio.size _)
      · contradiction }
  let mut current := machine mappings request.startBreak request.startBreak request.tid request.start files
  let mut mismatch := none
  for observed in request.steps, index in [1:request.steps.size + 1] do
    let outcome := match current.status with
      | .running address => decodeOutcome current.code address
      | _ => .ok
    -- Linux's values stand in for what the instruction leaves undefined.
    let linux (register : Reg) := BitVec.ofNat 64 observed.registers[registerOrder.toList.idxOf register]!
    let bytes (address : BitVec 64) := match observed.writes.find? (·.1 == address.toNat) with
      | some (_, byte) => Fin.ofNat 256 byte
      | none => current.memory address
    let next := step current ⟨observed.signFlag, observed.zeroFlag, observed.carryFlag,
      observed.overflowFlag, linux .rcx, linux .r11, linux .rax,
      if failed : syscallError (linux .rax) = true then ⟨linux .rax, failed⟩ else ⟨-5#64, by decide⟩, bytes, false⟩
    let (settled, writes, memory) := match request.maps.find? (·.1 == index) with
      | some (_, after) => (after, #[], differs mappings after next)
      | none =>
        let (settled, writes) := settle mappings next.memory
        (settled, writes, none)
    let model := snapshot next writes
    if outcome == .rejected || model != observed || memory.isSome then
      mismatch := some { step := index, model, decoded := outcome != .rejected, memory }
      break
    mappings := settled
    current := machine mappings next.kernel.breakStart next.kernel.programBreak next.kernel.tid model next.files
  let contents : File → List Nat
    | .pipe .. => []
    | .regular bytes | .stream _ bytes => bytes.map (·.val)
  return { mismatch
           stdout := contents (current.files.contents 1)
           stderr := contents (current.files.contents 2)
           named := request.inputs.named.map fun (path, _) =>
             (current.files.names (bytes path)).map fun id => contents (current.files.contents id) }

def layout (file : ByteArray) : Option Layout :=
  Exe.layout {
    size := file.size
    pages := (List.range ((file.size + 4095) / 4096)).map fun page =>
      (file.extract (4096 * page) (4096 * page + 4096)).data.foldr (fun byte value => byte.toNat + 256 * value) 0 }

def main : List String → IO Unit
  | [path] => do IO.println (toJson (layout (← IO.FS.readBinFile path))).compress
  | _ => do
    match Json.parse (← (← IO.getStdin).getLine) >>= fromJson? with
    | .ok request => IO.println (toJson (evaluate request)).compress
    | .error message => throw (IO.userError s!"invalid model request: {message}")
