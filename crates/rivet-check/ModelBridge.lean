module
public import Rivet
import all Rivet.Interpreter.Machine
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
  inputs : Inputs
  deriving FromJson

structure Mismatch where
  step : Nat
  before : Snapshot
  observed : Snapshot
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

def destination (s : MachineState) (w : Width) : Operand → Nat × Nat
  | .memory addr => ((addr.evaluate s.registers).toNat, w.bytes)
  | _ => (0, 0)

def writeRange (s : MachineState) : Op → Nat × Nat
  | .storeXmm _ addr _ => ((addr.evaluate s.registers).toNat, Internal.xmmBytes)
  | .binary _ w d _ | .shift _ w d _ | .rotate _ w d _ | .cmpxchg w d _ | .mov w d _
  | .not w d | .neg w d | .inc w d | .dec w d => destination s w d
  | .setcc _ d => destination s .byte d
  | .push _ | .call _ => ((s.registers .rsp - 8#64).toNat, 8)
  | .movs w _ | .stos w _ => ((s.registers .rdi).toNat, w.bytes)
  | .syscall => (0, 2^64)
  | _ => (0, 0)

private theorem outsideOperand {s : MachineState} {w : Width} {d : Operand} {a : BitVec 64}
    (v : BitVec w.bits)
    (h : ¬((destination s w d).1 ≤ a.toNat ∧ a.toNat < (destination s w d).1 + (destination s w d).2)) :
    (s.writeOperand w d v).memory a = s.memory a := by
  unfold MachineState.writeOperand
  cases d <;> first | rfl | skip
  simp only [destination] at h
  simp only [MachineState.writeMemory, Memory.storeBytes]
  exact ite_eq_right h

private theorem iteMem {p : Prop} [Decidable p] {t u s : MachineState} {a : BitVec 64}
    (ht : t.memory a = s.memory a) (hu : u.memory a = s.memory a) :
    (if p then t else u).memory a = s.memory a := by split <;> assumption

private theorem outsideRange (s : MachineState) (op : Op) (pc a : BitVec 64) (c : ArbitraryValues)
    (h : ¬((writeRange s op).1 ≤ a.toNat ∧ a.toNat < (writeRange s op).1 + (writeRange s op).2)) :
    (stepOp op pc s c).memory a = s.memory a := by
  cases op
  case syscall =>
    simp only [writeRange, Nat.zero_add] at h
    exact (h ⟨Nat.zero_le _, a.isLt⟩).elim
  all_goals dsimp only [writeRange] at h
  all_goals simp only [stepOp, MachineState.binary, next, MachineState.writeRegister, MachineState.writeMemory]
  all_goals repeat' first
    | apply iteMem
    | with_reducible rfl
    | exact outsideOperand _ h
    | exact ite_eq_right h
    | exact outsideOperand (d := .register _) _ (by simp [destination])
    | split

def changedBytes (mappings : Array Mapping) (memory : Memory) (range : Nat × Nat) :
    Array (Nat × Nat) := Id.run do
  let (base, length) := range
  if length == 0 then return #[]
  let mut writes := #[]
  for m in mappings do
    if m.access == .readWrite then
      for addr in [max base m.base : min (base + length) (m.base + m.bytes.size)] do
        let byte := (memory (UInt64.ofNat addr).toBitVec).val.toUInt8
        if byte != m.bytes[addr - m.base]! then writes := writes.push (addr, byte.toNat)
  return writes

def applyWrites (mappings : Array Mapping) (writes : Array (Nat × Nat)) : Array Mapping := Id.run do
  let mut result := mappings
  for (addr, byte) in writes do
    if let some i := result.findIdx? (fun m => m.holds (UInt64.ofNat addr).toBitVec) then
      result := result.modify i fun m => { m with bytes := m.bytes.set! (addr - m.base) byte.toUInt8 }
  return result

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

def checkStep (current : MachineState) (mappings : Array Mapping) (observed : Snapshot)
    (remap : Option (Array Mapping)) (before : Snapshot) (index : Nat) : Except Mismatch (BitVec 64 × FileSystem) := do
  -- A jump outside executable memory is a real fault, but an instruction Rivet cannot decode is not.
  let (decoded, range) := match current.status with
    | .running address => match current.code.fetch address with
      | some (_, op) => (true, writeRange current op)
      | none => ((current.code address).isNone, (0, 0))
    | _ => (true, (0, 0))
  -- Linux's values stand in for what the instruction leaves undefined.
  let linux (register : Reg) := BitVec.ofNat 64 observed.registers[registerOrder.toList.idxOf register]!
  let bytes (address : BitVec 64) := match observed.writes.find? (·.1 == address.toNat) with
    | some (_, byte) => Fin.ofNat 256 byte
    | none => current.memory address
  let next := step current ⟨observed.signFlag, observed.zeroFlag, observed.carryFlag,
    observed.overflowFlag, linux .rcx, linux .r11, linux .rax,
    if failed : syscallError (linux .rax) = true then ⟨linux .rax, failed⟩ else ⟨-5#64, by decide⟩, bytes, false⟩
  let (writes, memory) := match remap with
    | some after => (#[], differs mappings after next)
    | none => (changedBytes mappings next.memory range, none)
  let model := snapshot next writes
  if !decoded || model != observed || memory.isSome then
    throw { step := index, before, observed, model, decoded, memory }
  return (next.kernel.programBreak, next.files)

def readJson [FromJson α] (line : String) : IO α := do
  match Json.parse line >>= fromJson? with
  | .ok value => return value
  | .error message => throw (IO.userError s!"invalid model request: {message}")

def evaluate (request : Request) (input : IO.FS.Stream) : IO Outcome := do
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
    opens := fun id =>
      let mode : AccessMode := if id = 0 then .readOnly
        else if id = 1 && request.inputs.pipeStdout then .writeOnly else .readWrite
      ⟨id, 0, mode, false⟩
    descriptors := fun fd => if fd < 3#32 then some fd.toNat else none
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
        exact and_self_iff.mpr (Nat.lt_of_lt_of_le (show fd.toNat < 3 from lt) (Nat.le_add_right stdio.size _))
      · contradiction }
  let mut previous : Snapshot ← readJson (← input.getLine)
  let mut programBreak := request.startBreak
  let mut files := files
  let mut mismatch := none
  let mut index := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if mismatch.isSome then continue
    index := index + 1
    let (observed, remap) : Snapshot × Option (Array Mapping) ← readJson line
    let current := machine mappings request.startBreak programBreak request.tid previous files
    match checkStep current mappings observed remap previous index with
    | .error reason => mismatch := some reason
    | .ok (brk, updated) =>
      programBreak := brk
      files := updated
      previous := observed
      mappings := match remap with
        | some after => after
        | none => applyWrites mappings observed.writes
  let contents : File → List Nat
    | .pipe .. => []
    | .regular bytes | .stream _ bytes => bytes.map (·.val)
  return { mismatch
           stdout := contents (files.contents 1)
           stderr := contents (files.contents 2)
           named := request.inputs.named.map fun (path, _) =>
             (files.names (bytes path)).map fun id => contents (files.contents id) }

def layout (file : ByteArray) : Option Layout :=
  Exe.layout {
    size := file.size
    pages := (List.range ((file.size + 4095) / 4096)).map fun page =>
      (file.extract (4096 * page) (4096 * page + 4096)).data.foldr (fun byte value => byte.toNat + 256 * value) 0 }

def main : List String → IO Unit
  | [path] => do IO.println (toJson (layout (← IO.FS.readBinFile path))).compress
  | _ => do
    let input ← IO.getStdin
    IO.println (toJson (← evaluate (← readJson (← input.getLine)) input)).compress
