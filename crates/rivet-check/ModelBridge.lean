import Rivet
import X86Run.Processor
import X86Run.Run.Engine.Pick
import X86User.Exec.Load
import X86User.Exec.SystemRegs
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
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

structure Request where
  file : ByteArray
  cpu : Array (Array Nat)
  mappings : Array Mapping
  startBreak : BitVec 64
  tid : BitVec 64
  start : Snapshot
  steps : Array Snapshot
  maps : Array (Nat × Array Mapping)
  deriving FromJson

structure Mismatch where
  step : Nat
  model : Snapshot
  memory : Option Nat := none
  deriving ToJson

structure Outcome where
  mismatch : Option Mismatch
  stdout : List Nat
  stderr : List Nat
  deriving ToJson

def registerOrder : Array Reg := #[.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp,
  .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .fsBase]

namespace Replay
open X86 X86.User X86.User.Linux X86.User.Runner

abbrev Machine := UserMachine interface State

def os := kernel .any .alone

def start (h : UserConfig) (q : _root_.Request) : Option Machine := do
  let file : X86.User.File := ⟨q.file.size,fun i => (q.file[i]?.getD 0).toBitVec⟩
  let elf ← Elf.parse file
  let launch : Launch := {
    path := [], args := [[]], env := [], stackLimit := 0x800000, auxv := [], blocked := 0,
    ignored := 0, seccomp := fun _ _ => none, interpreter := .ofList [], fixedLayout := false,
    descriptors := [0,1,2], lowestFds := true, fdLimit := none, refusals := [], keepsIds := false }
  let boot := Host.boot ⟨h, Settings.usual 0, none⟩
  let choices := LoaderChoices.mk 0 q.tid
  let img := Load.processImage (Load.program boot launch choices file elf) none boot launch choices
  let .running pc := q.start.status | none
  guard (pc == img.regs.rip)
  let reg (i : Nat) := BitVec.ofNat 64 q.start.registers[i]!
  let gpr := (registerOrder.extract 0 16).zipIdx.foldl (fun t r =>
    t.set (Rivet.Internal.reg r.1) (reg r.2)) img.regs.gpr
  let vec := (Array.range 16).foldl (fun t i => t.set (.ofNat 5 i)
    (.ofNat 512 (q.start.xmmRegisters[i]!.foldr (fun w n => w + 2^32*n) 0))) img.regs.vec
  let regs := {img.regs with
    gpr, vec, fs.base := reg 16,
    flags := {img.regs.flags with
      sf := q.start.signFlag, zf := q.start.zeroFlag,
      cf := q.start.carryFlag, of := q.start.overflowFlag}}
  let atAddr := fun a => q.mappings.find? fun m => m.base ≤ a && a < m.base + m.bytes.size
  let pages : PageMap := .ofFn fun p => (atAddr (4096*p)).map fun m =>
    ⟨p, m.access.readable, m.access.writable, m.access.executable, .normal⟩
  let contents : Contents := .ofFn fun a => match atAddr a with
    | some m => m.bytes[a - m.base]!.toBitVec
    | none => 0#8
  let stack ← atAddr (reg 7).toNat
  -- The native trace does not include mmap_base. Infer it once from the first unhinted allocation.
  let base := q.maps.findSome? fun (i,_) => do
    let before ← (#[q.start] ++ q.steps)[i-1]?
    let after ← q.steps[i-1]?
    let r := BitVec.ofNat 64 after.registers[0]!
    guard (before.registers[0]! == 9 && before.registers[5]! == 0 && !isErrno r)
    return r.toNat / 4096 + pagesFor before.registers[4]!

  return {img with
    pages, contents, regs, mmapBase := base.getD img.mmapBase, brk := q.startBreak.toNat, stackLow := stack.base/4096,
    stackTop := stack.base + stack.bytes.size}.machine boot launch

def snapshot (u : UserRegs) (writes : Array (Nat × Nat)) : Snapshot where
  registers := registerOrder.map fun g =>
    (if g == .fsBase then u.fs.base else u.gpr.get (Rivet.Internal.reg g)).toNat
  xmmRegisters := (Array.range 16).map fun i =>
    (Array.range 4).map fun j => ((u.vec.get (.ofNat 5 i)).lane 32 j).toNat
  signFlag := u.flags.sf
  zeroFlag := u.flags.zf
  carryFlag := u.flags.cf
  overflowFlag := u.flags.of
  status := .running u.rip
  writes

def readAt (s : Machine) (addr : Nat) : X86.Byte :=
  match s.kernel.pages.get (addr / 4096) with
  | some page => s.mem.contents.get (page.frame * 4096 + addr % 4096)
  | none => 0

partial def reply (s : Machine) (pins : Pins) (observed : Snapshot) (q : Linux.Request) : Option q.Reply := do
  let r := BitVec.ofNat 64 observed.registers[0]!
  let .syscall op args _ := q | return ← (SyscallReply.mk r [] none).answer q
  let mut outputs := []
  let mut buffers := pins.held.reverse.filter (·.buffer.kind == .write)
  for arg in args do
    if let .output n := arg then
      let m := if isErrno r then 0 else if op == .read || op == .readv then min n r.toNat else n
      let mut bytes := #[]
      while bytes.size < m do
        let pin :: rest := buffers | none
        buffers := rest
        for j in [:min pin.buffer.size (m - bytes.size)] do
          let addr := pin.buffer.start.toNat + j
          let b := match observed.writes.find? (·.1 == addr) with
            | some (_,b) => BitVec.ofNat 8 b
            | none => readAt s addr
          bytes := bytes.push b
      outputs := bytes.toList :: outputs
  (SyscallReply.mk r outputs.reverse none).answer q

def oracle (h : UserConfig) (s : Machine) : Prog Regs → UserOracle
  | .ask (.choice d) _ => ⟨0, (h.cfg.profile d).pick false, none, none⟩
  | .ask (.fetch loc) _ => ⟨0, false, s.mem.fetched (.thread 0) loc, none⟩
  | .ask (.load loc) _ | .ask (.rmw _ loc _) _ =>
    ⟨(s.mem.contents.read (8 * loc.length) loc).toNat, false, none, none⟩
  | .ask (.platform (.readMsr index)) _ => ⟨0, false, none, (h.fixedMsr index).map (·.value)⟩
  | _ => ⟨0, false, none, none⟩

def choose (s : Machine) (observed : Snapshot) : (c : KernelChoice) → c.Ans
  | .verdict .. =>
    let r := BitVec.ofNat 64 observed.registers[0]!
    if isErrno r then .refuse (errnoOf r) else .allow (r.toNat / 4096)
  | c => pick 0 s.kernel 0 1 c

def action (h : UserConfig) (s : Machine) (observed : Snapshot) :
    UserMachineAction h.lastCore interface State :=
  if !(s.mem.buffer.get (.thread 0)).isEmpty then .propagate 0 0 else
  match s.threads.get 0 with
  | .ready _ => .start 0 0 (h.systemRegs 0) .initial
  | .running _ _ p => .execute 0 (oracle h s p)
  | .inKernel pins _ => .kernel 0 {emptyOracle with
      choice := fun c => some (choose s observed c)
      reply := reply s pins observed}
  | .absent => .stutter

structure Trace where
  machine : Machine
  stdout : Array Nat := #[]
  stderr : Array Nat := #[]
  touched : Option Loc := some []

partial def advance (h : UserConfig) (observed : Snapshot) (t : Trace) : Option Trace := do
  let s := t.machine
  let ((_,e),m) ← User.Interp.next x86Isa h os s (action h s observed)
  -- PTRACE_SINGLESTEP sets TF during SYSCALL, which saves it in R11.
  let m := match s.threads.get 0, m.threads.get 0 with
    | .inKernel .., .ready u =>
      m.setThread 0 (.ready {u with gpr := u.gpr.set .r11 (u.gpr.get .r11 ||| 0x100#64)})
    | _, _ => m
  let add := fun (fd : U64) (bytes : Array Nat) =>
    match e with
    | none => bytes
    | some event => bytes ++ ((bytesWritten fd event).map BitVec.toNat).toArray
  let touched := match s.threads.get 0 with
    | .inKernel .. => none
    | .running _ _ (.ask (.store _ data) _) => t.touched.map (data.loc ++ ·)
    | .running _ _ (.ask (.rmw _ loc _) _) => t.touched.map (loc ++ ·)
    | _ => t.touched
  let t := Trace.mk m (add 1 t.stdout) (add 2 t.stderr) touched
  if m.status.isSome then return t
  match m.threads.get 0 with
  | .ready _ => if (m.mem.buffer.get (.thread 0)).isEmpty then return t
                else advance h observed t
  | .absent => none
  | _ => advance h observed t

def updated (s : Machine) (touched : Option Loc) (maps : Array _root_.Mapping) :
    Array _root_.Mapping × Array (Nat × Nat) := Id.run do
  let mut after := #[]
  let mut changes := #[]
  for m in maps do
    let mut bytes := m.bytes
    if m.access == .readWrite then
      for p in [:pagesFor bytes.size] do
        let some page := s.kernel.pages.get (m.base / 4096 + p) | continue
        if touched.any (fun loc => !loc.any (· / 4096 == page.frame)) then continue
        for j in [:min 4096 (bytes.size - p*4096)] do
          let offset := p*4096+j
          let b := (s.mem.contents.get (page.frame*4096+j)).toNat.toUInt8
          if bytes[offset]! != b then
            changes := changes.push (m.base + offset, b.toNat)
            bytes := bytes.set! offset b
    after := after.push {m with bytes}
  return (after, changes)

def differs (s : Machine) (before after : Array _root_.Mapping) : Option Nat := Id.run do
  for m in before ++ after do
    for p in [:pagesFor m.bytes.size] do
      let addr := m.base + p * 4096
      let seen := after.find? fun b => b.base ≤ addr && addr < b.base + b.bytes.size
      let access := (seen.map (·.access)).getD .unmapped
      if Rivet.pageAccess (s.kernel.space.get (addr / 4096)) != access then return some addr
  for m in after do
    if m.access.readable then
      for i in [:m.bytes.size] do
        if (readAt s (m.base + i)).toNat.toUInt8 != m.bytes[i]! then return some (m.base + i)
  return none

def evaluate (q : _root_.Request) : Except String _root_.Outcome := do
  let cpu := cpuOf (processor q.cpu)
  unless supported cpu do throw "Rattle does not cover this CPUID configuration"
  let h := hostOf cpu
  let some initial := start h q | throw "Rattle could not initialize this ELF and trace"
  let mut t : Trace := {machine := initial}
  let mut maps := q.mappings
  let mut mismatch : Option Mismatch := none
  let mut previous := q.start
  for observed in q.steps, index in [1:q.steps.size+1] do
    let some next := advance h observed {t with touched := some []} | throw s!"no Rattle transition at native instruction {index}"
    t := next
    let m := t.machine
    let (updatedMaps,writes,memory) := match q.maps.find? (·.1 == index) with
      | some (_,after) => (after,#[],differs m maps after)
      | none =>
        let (after,writes) := updated m t.touched maps
        (after,writes,none)
    let model ← match m.status, m.threads.get 0 with
      | some (.exited code), _ => pure {previous with status := .exited code, writes}
      | some (.killed _), _ => pure {previous with status := .fault, writes}
      | none, .ready u => pure (snapshot u writes)
      | _, _ => throw "unsupported native trace boundary"
    if model != observed || memory.isSome then
      mismatch := some ⟨index,model,memory⟩
      break
    previous := model
    maps := updatedMaps
  return ⟨mismatch,t.stdout.toList,t.stderr.toList⟩
end Replay

def layout (file : ByteArray) : Option Layout :=
  Exe.layout {
    size := file.size
    pages := (List.range ((file.size + 4095) / 4096)).map fun page =>
      (file.extract (4096 * page) (4096 * page + 4096)).data.foldr (fun byte value => byte.toNat + 256 * value) 0 }

def main : List String → IO Unit
  | [path] => do IO.println (toJson (layout (← IO.FS.readBinFile path))).compress
  | _ => do
    match Json.parse (← (← IO.getStdin).getLine) >>= fromJson? with
    | .ok request => IO.println (toJson (← IO.ofExcept (Replay.evaluate request))).compress
    | .error message => throw (IO.userError s!"invalid model request: {message}")
