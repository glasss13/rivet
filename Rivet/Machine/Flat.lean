module
public import Rivet.Machine.Slots
public import Rivet.Machine.Run
public import Rivet.Laws.Changes
public import Rivet.Laws.Regions
public import Rivet.Laws.Files
import Rivet.Machine.Start
import all Rivet.Machine.Memory
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def reg : Rivet.Reg → Gpr
  | .rax => .rax
  | .rbx => .rbx
  | .rcx => .rcx
  | .rdx => .rdx
  | .rdi => .rdi
  | .rsi => .rsi
  | .rsp => .rsp
  | .rbp => .rbp
  | .r8 => .r8
  | .r9 => .r9
  | .r10 => .r10
  | .r11 => .r11
  | .r12 => .r12
  | .r13 => .r13
  | .r14 => .r14
  | .r15 => .r15
  | .fsBase => .r31

def access : AccessKind → Rivet.Access → Bool
  | .read => Rivet.Access.readable
  | .write => Rivet.Access.writable
  | .execute => Rivet.Access.executable
  | _ => fun _ => false

def _root_.Rivet.pageAccess : Option Mapping → Rivet.Access
  | none => .unmapped
  | some m =>
    if !m.readable then .protNone
    else if m.writable then .readWrite
    else if m.executable then .readExec
    else .readOnly

def rights (pages : PageMap) (p : BitVec 64) :=
  pageAccess (pages.space.get (p.toNat / pageBytes))

def bytesAtAddress (pages : PageMap) (mem : Contents) : Rivet.Memory := fun p =>
  match pages.space.get (p.toNat / pageBytes) with
  | some m => (mem.get (m.frame * pageBytes + p.toNat % pageBytes)).toFin
  | none => 0

def observeKernel (x : State) : Rivet.Kernel :=
  ⟨rights x.pages, BitVec.ofNat 64 x.startBrk, BitVec.ofNat 64 x.brk, (x.task 0).tid⟩

structure Layout (X : Context) (pages : PageMap) (next : Nat) (mem : Contents) : Prop where
  unique : ∀ i j m n, pages.get i = some m → pages.get j = some n → m.frame = n.frame → i = j
  bound : ∀ i m, pages.get i = some m → m.frame < next
  unused : ∀ pa, next * pageBytes ≤ pa → mem.get pa = 0#8 ∧ X.footprint.allows .write pa
  low : ∀ p, (rights pages p).readable → p.toNat < taskSize
  owned : ∀ k p, access k (rights pages p) →
    ∃ pa, pages.space.lookup k p.toNat = some pa ∧ X.footprint.allows k pa

namespace Layout
variable {X pages next mem} (l : Layout X pages next mem)
include l

theorem distinct {la a : Nat} {m : Mapping} {k : AccessKind}
    (found : pages.space.lookup k la = some a) {q : Nat}
    (mapped : pages.space.get (q / pageBytes) = some m)
    (eq : m.frame * pageBytes + q % pageBytes = a) : la = q := by
  obtain ⟨n,whereAt,e⟩ := AddressSpace.mapping_of_address found
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp whereAt
  simp only [UserPage.promised,pageBytes] at e eq
  have same := l.unique _ _ v u hv hu (by omega)
  unfold pageBytes at same
  omega

theorem apart : pages.space.Apart := by
  intro k k' p q a found other
  obtain ⟨m,mapped,e⟩ := AddressSpace.mapping_of_address other
  exact l.distinct found mapped e

theorem allocated (k la pa) (found : pages.space.lookup k la = some pa) : pa < next * pageBytes := by
  obtain ⟨m,mapped,rfl⟩ := AddressSpace.mapping_of_address found
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have := l.bound _ _ hu
  change u.frame * pageBytes + la % pageBytes < _
  unfold pageBytes
  omega

theorem store (start : Nat) (data : List Byte) :
    Layout X pages next (pages.space.store mem start data) := by
  refine {l with unused := ?_}
  intro pa bound
  rw [AddressSpace.store,Contents.get_write,written_outside]
  · exact l.unused pa bound
  intro inside
  obtain ⟨⟨a,b⟩,hit,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,_,found⟩ := AddressSpace.mem_loc (List.of_mem_zip hit).1
  exact Nat.not_lt_of_le bound (l.allocated _ _ _ found)

end Layout

structure MemoryView (X : Context) (kernel : Rivet.Kernel) (memory : Rivet.Memory)
    (mm : MmState) (mem : Contents) : Prop extends Layout X mm.pages mm.nextFrame mem where
  permissions : kernel.access = rights mm.pages
  contents : memory = bytesAtAddress mm.pages mem

abbrev Flat (X : Context) (s : MachineState) (v : V) :=
  MemoryView X s.kernel s.memory v.kernel.mm v.mem

def xmmIndex (r : Xmm) := BitVec.ofNat 5 r.ctorIdx

def observe (initial : FileSystem) (a : Visible) (v : V) : MachineState where
  registers g := if g = .fsBase then a.fsBase else a.gpr.get (reg g)
  xmmRegisters g := (a.vec.get (xmmIndex g)).zext 128
  signFlag := a.flags.sf
  zeroFlag := a.flags.zf
  carryFlag := a.flags.cf
  overflowFlag := a.flags.of
  memory := bytesAtAddress v.kernel.pages v.mem
  kernel := observeKernel v.kernel
  files := v.trace.foldl updateFiles initial
  status := .running a.rip

structure System (state : State) : Prop where
  pid : (state.task 0).tid = state.pid
  passes : ∀ call, (state.task 0).seccomp.Passes call
  inherited : ∀ n, state.Inherits 0 n
  active : ∀ page, state.mm.lazyFree page = false
  seeds : state.seeds = []
  faults : state.expectedFaults = []
  null : state.pages.get 0 = none

structure Valid (X : Context) (a : Visible) (v : V) : Prop where
  layout : Layout X v.kernel.pages v.kernel.nextFrame v.mem
  system : System v.kernel
  forward : a.flags.df = false

structure Snapshot (X : Context) (s : MachineState) (a : Visible) (v : V) : Prop where
  valid : Valid X a v
  eq : s = observe X.initial a v

namespace Snapshot

variable {X : Context} {s : MachineState} {a : Visible} {v : V} (m : Snapshot X s a v)
include m

theorem flat : Flat X s v := by rw [m.eq]; exact ⟨m.valid.layout,rfl,rfl⟩
theorem system : System v.kernel := m.valid.system
theorem forward : a.flags.df = false := m.valid.forward
theorem pc : s.status = .running a.rip := by rw [m.eq]; rfl
theorem regs (g) (ne : g ≠ .fsBase) : a.gpr.get (reg g) = s.registers g := by
  rw [m.eq]; exact (ite_eq_right ne).symm
theorem zf : a.flags.zf = s.zeroFlag := by rw [m.eq]; rfl
theorem cf : a.flags.cf = s.carryFlag := by rw [m.eq]; rfl
theorem sf : a.flags.sf = s.signFlag := by rw [m.eq]; rfl
theorem ov : a.flags.of = s.overflowFlag := by rw [m.eq]; rfl
theorem fs : a.fsBase = s.registers .fsBase := by rw [m.eq]; rfl
theorem xmm (r) : (a.vec.get (xmmIndex r)).zext 128 = s.xmmRegisters r := by rw [m.eq]; rfl
theorem files : s.files = v.trace.foldl updateFiles X.initial := by rw [m.eq]; rfl
theorem kernel : s.kernel = observeKernel v.kernel := by rw [m.eq]; rfl

theorem jump (pc : U64) : Snapshot X {s with status := .running pc} {a with rip := pc} v := by
  obtain ⟨ok,rfl⟩ := m
  exact ⟨⟨ok.layout,ok.system,ok.forward⟩,rfl⟩

theorem store {memory : Rivet.Memory} {mem : Contents}
    (h : MemoryView X s.kernel memory v.kernel.mm mem) :
    Snapshot X {s with memory} a {v with mem} := by
  obtain ⟨ok,rfl⟩ := m
  rw [h.contents]
  exact ⟨⟨h.toLayout,ok.system,ok.forward⟩,rfl⟩

theorem flags {f : Flags} {z c n o : Bool}
    (zf : f.zf = z) (cf : f.cf = c) (sf : f.sf = n) (ov : f.of = o) (df : f.df = false) :
    Snapshot X {s with zeroFlag := z, carryFlag := c, signFlag := n, overflowFlag := o}
      {a with flags := f} v := by
  obtain ⟨ok,rfl⟩ := m
  subst_vars
  exact ⟨⟨ok.layout,ok.system,df⟩,rfl⟩

theorem gprs {rs : Rivet.Reg → U64} {gpr : Table Gpr U64} {fsBase : U64}
    (values : ∀ g, g ≠ .fsBase → gpr.get (reg g) = rs g) (fs : fsBase = rs .fsBase) :
    Snapshot X {s with registers := rs} {a with gpr, fsBase} v := by
  obtain ⟨ok,rfl⟩ := m
  have eq : rs = (observe X.initial {a with gpr, fsBase} v).registers := by
    funext g
    by_cases same : g = .fsBase
    · subst g; exact fs.symm
    exact (values g same).symm.trans (ite_eq_right same).symm
  rw [eq]
  exact ⟨⟨ok.layout,ok.system,ok.forward⟩,rfl⟩

theorem vectors {rs : Xmm → Bits 128} {vec : Table VReg (Bits 512)}
    (values : ∀ i, (vec.get (xmmIndex i)).zext 128 = rs i) :
    Snapshot X {s with xmmRegisters := rs} {a with vec} v := by
  obtain ⟨ok,rfl⟩ := m
  rw [← funext values]
  exact ⟨⟨ok.layout,ok.system,ok.forward⟩,rfl⟩

theorem world {w : V} {k : Rivet.Kernel} {memory : Rivet.Memory} {files : FileSystem}
    (flat : MemoryView X k memory w.kernel.mm w.mem)
    (kernel : k = observeKernel w.kernel) (system : System w.kernel)
    (io : files = w.trace.foldl updateFiles X.initial) :
    Snapshot X {s with kernel := k, memory, files} a w := by
  refine ⟨⟨flat.toLayout,system,m.forward⟩,?_⟩
  rw [m.eq,flat.contents,kernel,io]
  rfl

end Snapshot

abbrev stream (m : Rivet.Memory) (p : BitVec 64) (n : Nat) : List Byte :=
  (readSlice m p n).map (fun b => BitVec.ofFin b)

theorem word_bytes (p : BitVec 64) {n} (w : Bits n) (small : n ≤ 128) : stream (littleEndianAt w p) p (n / 8) = w.toBytes := by
  simp only [stream, readSlice, List.map_map, Bits.toBytes]
  apply List.map_congr_left
  intro i hi
  have lim := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  simp only [Function.comp_apply, littleEndianAt, show p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofFin,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega), Bits.lane, Bits.slice,
    Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem read_bytes (m : Rivet.Memory) (p : BitVec 64) {n} (small : n ≤ 16) :
    stream m p n = Bits.toBytes (readLittleEndian m p n) := by
  rw [← word_bytes p _ (by omega), show (8 * n) / 8 = n by omega]
  apply congrArg (List.map _)
  apply readSlice_eq_iff_readLittleEndian.mpr
  rw [readLittleEndian_littleEndianAt 0 (by simp) (by omega)]
  simp

variable {X : Context} {s : MachineState} {a : Visible} {v : V} {p : BitVec 64} {k : AccessKind}

theorem Flat.absent (h : Flat X s v) (p : BitVec 64)
    (free : v.kernel.pages.get (p.toNat / pageBytes) = none) : s.kernel.access p = .unmapped := by
  simp [h.permissions,rights,PageMap.space,free,pageAccess]

theorem Flat.low (h : Flat X s v) (p : BitVec 64) (ok : (s.kernel.access p).readable) : p.toNat < taskSize :=
  h.toLayout.low p (h.permissions ▸ ok)

theorem Flat.byte (h : Flat X s v) (k : AccessKind) (p : BitVec 64) (ok : access k (s.kernel.access p)) :
    ∃ pa, v.kernel.space.lookup k p.toNat = some pa ∧
      v.mem.get pa = BitVec.ofFin (s.memory p) ∧ X.footprint.allows k pa := by
  obtain ⟨pa,find,allow⟩ := h.owned k p (h.permissions ▸ ok)
  refine ⟨pa,find,?_,allow⟩
  obtain ⟨m,mapped,rfl⟩ := AddressSpace.mapping_of_address find
  rw [h.contents,bytesAtAddress,mapped]

theorem Flat.bytes (h : Flat X s v) {n} (per : permits s.kernel (access k) p n) :
    PointsTo v.kernel.space X.footprint v.mem k p.toNat (stream s.memory p n) := by
  obtain ⟨fits, allowed⟩ := Rivet.Internal.permits_iff.mp per
  constructor
  intro i b hit
  have hi := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [stream, readSlice, List.length_map, List.length_range] at hi
  simp only [stream, readSlice, List.getElem?_map, List.getElem?_range hi, Option.map_some] at hit
  have eq : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by bv_omega
  have hb := h.byte k (p + BitVec.ofNat 64 i) (allowed _ (by rw [eq]; omega) (by rw [eq]; omega))
  rw [eq] at hb
  cases hit
  exact hb

theorem Flat.word (h : Flat X s v) {n} (per : permits s.kernel (access k) p n) (small : n ≤ 16 := by decide) :
    PointsTo v.kernel.space X.footprint v.mem k p.toNat (Bits.toBytes (readLittleEndian s.memory p n)) := by
  rw [← read_bytes _ _ small]
  exact h.bytes per

theorem Flat.store (h : Flat X s v) {n : Nat} (per : permits s.kernel Access.writable p n)
    (values : Rivet.Memory) (bytes : List Byte) (size : bytes.length ≤ n)
    (eqBytes : stream values p n = bytes ++ (stream s.memory p n).drop bytes.length) :
    Flat X {s with memory := s.memory.storeBytes p n values}
      {v with mem := v.kernel.space.store v.mem p.toNat bytes} := by
  refine ⟨h.toLayout.store _ _, h.permissions, ?_⟩
  funext q
  change s.memory.storeBytes p n values q = bytesAtAddress v.kernel.pages
    (v.kernel.space.store v.mem p.toNat bytes) q
  rw [Rivet.Memory.storeBytes]
  split
  next inside =>
    have room := h.bytes (k := .write) per
    have len : (stream s.memory p n).length = n := by simp [stream,readSlice]
    have after := room.store (bytes := bytes) room h.apart (by rw [len]; exact size)
    rw [← eqBytes] at after
    let i := q.toNat - p.toNat
    have off : p.toNat + i = q.toNat := by unfold i; omega
    have iq : i < n := by unfold i; omega
    have eq : p + BitVec.ofNat 64 i = q := by bv_omega
    have hit : (stream values p n)[i]? = some (BitVec.ofFin (values q)) := by
      simp only [stream, readSlice, List.getElem?_map, List.getElem?_range iq, Option.map_some, eq]
    obtain ⟨other, found, value, _⟩ := after.byte i _ hit
    rw [off] at found
    obtain ⟨m,mapped,rfl⟩ := AddressSpace.mapping_of_address found
    change v.kernel.pages.space.get _ = some m at mapped
    rw [bytesAtAddress,mapped]
    exact (congrArg BitVec.toFin value).symm
  next outside =>
    rw [h.contents,bytesAtAddress,bytesAtAddress]
    cases eq : v.kernel.pages.space.get (q.toNat / pageBytes) with
    | none => rfl
    | some m =>
      simp only
      rw [AddressSpace.store,Contents.get_write,written_outside]
      intro hit
      obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨i,lt,found⟩ := AddressSpace.mem_loc (List.of_mem_zip mem).1
      have := h.toLayout.distinct found eq rfl
      omega

theorem Flat.write (h : Flat X s v) {n : Nat} (small : n ≤ 128) (per : permits s.kernel Access.writable p (n / 8))
    (val : Bits n) :
    Flat X {s with memory := s.memory.storeBytes p (n / 8) (littleEndianAt val p)} {v with mem := v.kernel.space.store v.mem p.toNat val.toBytes} := by
  refine h.store per _ _ (by rw [length_toBytes]; exact Nat.le_refl _) ?_
  rw [word_bytes p val small, length_toBytes, List.drop_eq_nil_of_le (by simp [stream,readSlice]),List.append_nil]

theorem Flat.receive (h : Flat X s v) {n : Nat} (per : permits s.kernel Access.writable p n)
    (data : List (Fin 256)) (size : data.length ≤ n) :
    Flat X {s with memory := s.memory.storeBytes p n (bytesAt data p s.memory)}
      {v with mem := v.kernel.space.store v.mem p.toNat (data.map BitVec.ofFin)} := by
  refine h.store per _ _ (by simpa) ?_
  have fits := (permits_iff.mp per).1
  simp only [stream, readSlice_bytesAt (base := p) (address := p) (size := n) 0 (by simp) (by omega), List.drop_zero,
    Nat.sub_zero,List.take_of_length_le size,List.map_append,List.length_map,List.map_drop]

end Rivet.Internal
