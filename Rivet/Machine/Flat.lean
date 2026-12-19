module
public import Rivet.Machine.Slots
public import Rivet.Machine.Run
public import Rivet.Laws.Changes
public import Rivet.Laws.Regions
public import Rivet.Laws.Files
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

structure Layout (X : Context) (kernel : Rivet.Kernel) (pages : PageMap) (next : Nat) (mem : Contents) : Prop where
  apart : pages.space.Apart
  absent : ∀ p : U64, pages.get (p.toNat / pageBytes) = none → kernel.access p = .unmapped
  allocated : ∀ k la pa, pages.space.lookup k la = some pa → pa < next * pageBytes
  unused : ∀ pa, next * pageBytes ≤ pa → mem.get pa = 0#8 ∧ X.footprint.allows .write pa

theorem Layout.store {X kernel pages next mem} (l : Layout X kernel pages next mem)
    (start : Nat) (data : List Byte) :
    Layout X kernel pages next (pages.space.store mem start data) := by
  refine ⟨l.apart,l.absent,l.allocated,?_⟩
  intro pa bound
  rw [AddressSpace.store,Contents.get_write,written_outside]
  · exact l.unused pa bound
  intro inside
  obtain ⟨⟨a,b⟩,hit,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,_,found⟩ := AddressSpace.mem_loc (List.of_mem_zip hit).1
  exact Nat.not_lt_of_le bound (l.allocated _ _ _ found)

structure MemoryMatch (X : Context) (kernel : Rivet.Kernel) (memory : Rivet.Memory)
    (mm : MmState) (mem : Contents) : Prop extends Layout X kernel mm.pages mm.nextFrame mem where
  low : ∀ p, (kernel.access p).readable → p.toNat < taskSize
  byte : ∀ k p, access k (kernel.access p) →
    ∃ pa, mm.pages.space.lookup k p.toNat = some pa ∧
      mem.get pa = BitVec.ofFin (memory p) ∧ X.footprint.allows k pa

abbrev Flat (X : Context) (s : MachineState) (v : V) :=
  MemoryMatch X s.kernel s.memory v.kernel.mm v.mem

def xmmIndex (r : Xmm) := BitVec.ofNat 5 r.ctorIdx

structure System (kernel : Rivet.Kernel) (state : State) : Prop where
  tid : kernel.tid = (state.task 0).tid
  pid : kernel.tid = state.pid
  low : kernel.breakStart = BitVec.ofNat 64 state.startBrk
  brk : kernel.programBreak = BitVec.ofNat 64 state.brk
  passes : ∀ call, (state.task 0).seccomp.Passes call
  inherited : ∀ n, state.Inherits 0 n
  active : ∀ page, state.mm.lazyFree page = false
  seeds : state.seeds = []
  faults : state.expectedFaults = []
  null : kernel.access 0#64 = .unmapped

structure Matches (X : Context) (s : MachineState) (a : Visible) (v : V) : Prop where
  flat : Flat X s v
  pc : s.status = .running a.rip
  regs : ∀ g, g ≠ .fsBase → a.gpr.get (reg g) = s.registers g
  zf : a.flags.zf = s.zeroFlag
  cf : a.flags.cf = s.carryFlag
  sf : a.flags.sf = s.signFlag
  ov : a.flags.of = s.overflowFlag
  fs : a.fsBase = s.registers .fsBase
  xmm : ∀ r, (a.vec.get (xmmIndex r)).zext 128 = s.xmmRegisters r
  files : s.files = v.trace.foldl updateFiles X.initial
  system : System s.kernel v.kernel
  forward : a.flags.df = false


abbrev stream (m : Rivet.Memory) (p : U64) (n : Nat) : List Byte :=
  (readSlice m p n).map (fun b => BitVec.ofFin b)

theorem word_bytes (p : U64) {n} (w : Bits n) (small : n ≤ 128) : stream (littleEndianAt w p) p (n / 8) = w.toBytes := by
  simp only [stream, readSlice, List.map_map, Bits.toBytes]
  apply List.map_congr_left
  intro i hi
  have lim := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  simp only [Function.comp_apply, littleEndianAt, show p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofFin,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega), Bits.lane, Bits.slice,
    Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem read_bytes (m : Rivet.Memory) (p : U64) {n} (small : n ≤ 16) :
    stream m p n = Bits.toBytes (readLittleEndian m p n) := by
  rw [← word_bytes p _ (by omega), show (8 * n) / 8 = n by omega]
  apply congrArg (List.map _)
  apply readSlice_eq_iff_readLittleEndian.mpr
  rw [readLittleEndian_littleEndianAt 0 (by simp) (by omega)]
  simp

variable {X : Context} {s : MachineState} {a : Visible} {v : V} {p : BitVec 64} {k : AccessKind}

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
  refine ⟨h.toLayout.store _ _, h.low, ?_⟩
  intro k q ok
  change access k (s.kernel.access q) = true at ok
  obtain ⟨pa, find, old, allow⟩ := h.byte k q ok
  refine ⟨pa, find, ?_, allow⟩
  change (v.kernel.space.store v.mem p.toNat bytes).get pa =
    BitVec.ofFin (s.memory.storeBytes p n values q)
  rw [Rivet.Memory.storeBytes]
  split
  next inside =>
    obtain ⟨fits, allowed⟩ := Rivet.Internal.permits_iff.mp per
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
    cases AddressSpace.address_unique find found
    exact value
  next outside =>
    have before : PointsTo v.kernel.space X.footprint v.mem k q.toNat [BitVec.ofFin (s.memory q)] := by
      constructor
      rintro (_ | i) b hit
      · cases hit; exact ⟨pa, find, old, allow⟩
      · simp at hit
    have after := before.store_outside (more := bytes) (start := p.toNat) h.apart
      (by rw [List.length_singleton]; change ¬(_ ∧ q.toNat < p.toNat + n) at outside; omega)
    obtain ⟨other, found, value, _⟩ := after.head
    cases AddressSpace.address_unique find found
    exact value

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
