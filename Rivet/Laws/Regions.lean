module
public import Rivet.Laws.Memory
public import Rivet.Laws.Changes
public import Rivet.Laws.SimpSet
import all Rivet.Interpreter.Memory
@[expose] public section
namespace Rivet

@[ext] theorem Region.ext {first second : Region} (base : first.base = second.base)
    (length : first.length = second.length) : first = second := by
  cases first; cases second; simp_all

structure Region.Has (r : Region) (pointer : BitVec 64) (size : Nat) : Prop where
  start : r.base ≤ pointer.toNat
  finish : pointer.toNat + size ≤ r.base + r.length

theorem Region.Has.fits {r : Region} {pointer : BitVec 64} {size : Nat} (placed : r.Has pointer size) :
    pointer.toNat + size ≤ 2^64 :=
  Nat.le_trans placed.finish r.fits

def Region.Apart (first second : Region) : Prop :=
  RangesApart first.base (first.base + first.length) second.base (second.base + second.length)

@[rivet] theorem Internal.Region.root_base (start : BitVec 64) (length : Nat)
    (fits : start.toNat + length ≤ 2^64) : (Internal.Region.root start length fits).base = start.toNat := by
  unfold Internal.Region.root; rfl

@[rivet] theorem Internal.Region.root_length (start : BitVec 64) (length : Nat)
    (fits : start.toNat + length ≤ 2^64) : (Internal.Region.root start length fits).length = length := by
  unfold Internal.Region.root; rfl

theorem Internal.Region.root_has (start : BitVec 64) (length : Nat)
    (fits : start.toNat + length ≤ 2^64) : (Internal.Region.root start length fits).Has start length :=
  ⟨Nat.le_of_eq (Internal.Region.root_base ..),
    Nat.le_of_eq (by rw [Internal.Region.root_base, Internal.Region.root_length])⟩

abbrev Region.emptyAt (pointer : BitVec 64) : Region :=
  Internal.Region.root pointer 0 (Nat.le_of_lt pointer.isLt)

@[no_expose] def Region.«at» (r : Region) (pointer : BitVec 64) (length : Nat)
    (placed : r.Has pointer length := by rivet_known) : Region :=
  { base := pointer.toNat, length, fits := placed.fits }

theorem Region.base_at (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    (r.at pointer length placed).base = pointer.toNat := by
  unfold Region.at; rfl

@[rivet] theorem Region.length_at (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    (r.at pointer length placed).length = length := by
  unfold Region.at; rfl

theorem Region.has_at (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    (r.at pointer length placed).Has pointer length :=
  ⟨Nat.le_of_eq (Region.base_at r pointer length placed).symm,
    Nat.le_of_eq (by rw [Region.base_at, Region.length_at])⟩

def Region.Same (r : Region) (earlier later : Memory) : Prop :=
  ∀ address, r.Contains address → earlier address = later address

theorem Region.Same.storeBytes_inside {r : Region} {memory bytes : Memory} {pointer : BitVec 64} {size : Nat}
    (start : pointer.toNat ≤ r.base) (finish : r.base + r.length ≤ pointer.toNat + size) :
    r.Same bytes (memory.storeBytes pointer size bytes) := by
  intro address inside
  exact (ite_eq_left ⟨Nat.le_trans start inside.1, Nat.lt_of_lt_of_le inside.2 finish⟩).symm

theorem Region.Same.storeBytes_apart {r : Region} {memory bytes : Memory} {pointer : BitVec 64} {size : Nat}
    (apart : RangesApart r.base (r.base + r.length) pointer.toNat (pointer.toNat + size)) :
    r.Same memory (memory.storeBytes pointer size bytes) := by
  intro address inside
  unfold Region.Contains at inside
  exact (ite_eq_right (by omega)).symm

def Kernel.All (kernel : Kernel) (region : Region) (test : Access → Bool) : Prop :=
  ∀ address, region.Contains address → test (kernel.access address) = true

abbrev Kernel.Readable (kernel : Kernel) (region : Region) : Prop := kernel.All region Access.readable
abbrev Kernel.Writable (kernel : Kernel) (region : Region) : Prop := kernel.All region Access.writable
abbrev Kernel.Unmapped (kernel : Kernel) (region : Region) : Prop := kernel.All region (· == .unmapped)

theorem Kernel.Writable.readable {kernel : Kernel} {r : Region} (writes : kernel.Writable r) : kernel.Readable r := by
  intro address inside
  have h := writes address inside
  cases hacc : kernel.access address <;> simp_all [Access.writable, Access.readable]

structure Kernel.FreshMapping (kernel : Kernel) (region : Region) (base : BitVec 64) (size : Nat) : Prop where
  positive : 0 < size
  low : 4096 ≤ base.toNat
  aligned : base.toNat % 4096 = 0
  below : base.toNat + size ≤ 2^63
  placed : region.Has base size
  length : region.length = size
  unmapped : kernel.Unmapped region

theorem Kernel.All.apart {kernel : Kernel} {first second : Region} {p q : Access → Bool}
    (left : kernel.All first p) (right : kernel.All second q)
    (disjoint : ∀ access, p access = true → q access = true → False := by intro access; cases access <;> decide) :
    first.Apart second := by
  have := first.fits
  have := second.fits
  apply Classical.byContradiction
  intro overlap
  unfold Region.Apart at overlap
  let address := BitVec.ofNat 64 (max first.base second.base)
  exact disjoint (kernel.access address)
    (left address (by simp only [address, Region.Contains, BitVec.toNat_ofNat]; omega))
    (right address (by simp only [address, Region.Contains, BitVec.toNat_ofNat]; omega))

theorem Region.Has.subrange {r : Region} {pointer : BitVec 64} {size : Nat} (placed : r.Has pointer size)
    {inner : BitVec 64} {less : Nat} (start : pointer.toNat ≤ inner.toNat)
    (finish : inner.toNat + less ≤ pointer.toNat + size) : r.Has inner less :=
  ⟨by have := placed.start; omega, by have := placed.finish; omega⟩

theorem Region.Same.readSlice {r : Region} {earlier later : Memory} (same : r.Same earlier later) {pointer : BitVec 64}
    {size : Nat} (placed : r.Has pointer size) : Rivet.readSlice earlier pointer size = Rivet.readSlice later pointer size := by
  have := r.fits
  have := placed.start
  have := placed.finish
  refine List.map_congr_left fun offset member => same _ ⟨?_, ?_⟩ <;> rw [List.mem_range] at member <;> bv_omega

theorem MachineState.SameExcept.sameOn {t s : MachineState} {c : Changes} (kept : t.SameExcept s c) (r : Region)
    (misses : ∀ other ∈ c.memory, r.Apart other) (limited : c.unrestricted = false := by rfl)
    (keeps : c.kernel = none ∨ s.kernel.All r Access.mapped ∧ ∀ other ∈ c.remapped, r.Apart other := by exact .inl rfl) :
    r.Same s.memory t.memory := by
  intro address inside
  have outside {other : Region} (apart : r.Apart other) : ¬ other.Contains address := by
    unfold Region.Apart at apart
    unfold Region.Contains at *
    omega
  refine (kept.sameMemory limited address ?_ fun other member => outside (misses other member)).symm
  rcases keeps with same | ⟨mapped, away⟩
  · simp [Changes.Keeps, Changes.remapped, same]
  · exact ⟨fun _ => mapped address inside, fun other member => outside (away other member)⟩

theorem MachineState.SameExcept.allOn {t s : MachineState} {c : Changes} (kept : t.SameExcept s c) (r : Region)
    (misses : ∀ other ∈ c.remapped, r.Apart other) {test : Access → Bool} (holds : s.kernel.All r test)
    (limited : c.unrestricted = false) (mapped : test .unmapped = false) : t.kernel.All r test := by
  intro address inside
  rw [kept.sameAccess limited address ⟨fun _ => ?_, fun other member => ?_⟩]
  · exact holds address inside
  · have := holds address inside
    cases h : s.kernel.access address <;> simp_all [Access.mapped]
  · have := misses other member
    unfold Region.Apart at this
    unfold Region.Contains at *
    omega

namespace Internal

theorem Region.Apart.symm {first second : Region} (apart : first.Apart second) : second.Apart first := by
  unfold Region.Apart at *
  omega

theorem Region.Apart.of_empty {a b : Region} (empty : a.length ≤ 0) : a.Apart b := by
  unfold Region.Apart
  omega

def Region.Inside (inner outer : Region) : Prop :=
  outer.base ≤ inner.base ∧ inner.base + inner.length ≤ outer.base + outer.length

theorem Region.Inside.refl (r : Region) : Region.Inside r r := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Region.Inside.at (r : Region) (p : BitVec 64) (n : Nat) (placed : r.Has p n)
    (outer : Region) (within : outer.Has p n) : Region.Inside (r.at p n placed) outer := by
  simp only [Region.Inside, Region.base_at, Region.length_at]
  exact ⟨within.start, within.finish⟩

theorem Region.Inside.trans {a b c : Region} (first : Region.Inside a b) (second : Region.Inside b c) :
    Region.Inside a c := by
  simp only [Region.Inside] at *; omega

theorem Region.Inside.at_of_full_length {inner parent : Region} {pointer : BitVec 64} {size : Nat}
    (placed : parent.Has pointer size) (fills : parent.length ≤ size) (within : Region.Inside inner parent) :
    Region.Inside inner (parent.at pointer size placed) := by
  have := placed.start
  have := placed.finish
  simp only [Region.Inside, Region.base_at, Region.length_at] at within ⊢
  omega

theorem Region.Inside.of_start {a b : Region} {pointer other start : BitVec 64} {i j n m : Nat}
    (first : a.base = pointer.toNat) (placed : pointer = start + BitVec.ofNat 64 i)
    (second : b.base = other.toNat) (otherPlaced : other = start + BitVec.ofNat 64 j)
    (length : a.length = n) (room : b.length = m)
    (fits : decide ((i + (2^64 - j % 2^64)) % 2^64 + n ≤ m ∧ (i + (2^64 - j % 2^64)) % 2^64 < m) = true) :
    Region.Inside a b := by
  have := of_decide_eq_true fits
  subst placed otherPlaced
  have := a.fits
  have := b.fits
  simp only [Region.Inside, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem Region.Apart.of_start {a b : Region} {pointer other start : BitVec 64} {i j n m : Nat}
    (first : a.base = pointer.toNat) (placed : pointer = start + BitVec.ofNat 64 i)
    (second : b.base = other.toNat) (otherPlaced : other = start + BitVec.ofNat 64 j)
    (length : a.length = n) (room : b.length = m)
    (apart : decide (n ≤ (j + (2^64 - i % 2^64)) % 2^64 ∧ (j + (2^64 - i % 2^64)) % 2^64 + m ≤ 2^64) = true) :
    a.Apart b := by
  have := of_decide_eq_true apart
  subst placed otherPlaced
  have := a.fits
  have := b.fits
  simp only [Region.Apart, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem Region.Apart.inside {a b x y : Region} (apart : x.Apart y) (first : Region.Inside a x)
    (second : Region.Inside b y) : a.Apart b := by
  simp only [Region.Apart, Region.Inside] at *; omega

theorem Region.Has.inside {a b : Region} {pointer : BitVec 64} {size : Nat} (placed : a.Has pointer size)
    (inside : Region.Inside a b) : b.Has pointer size := by
  have := placed.start
  have := placed.finish
  simp only [Region.Inside] at inside
  exact ⟨by omega, by omega⟩

theorem Kernel.All.inside {kernel : Kernel} {a b : Region} {test : Access → Bool} (holds : kernel.All b test)
    (inside : Region.Inside a b) : kernel.All a test := by
  intro address within
  apply holds
  simp only [Region.Contains, Region.Inside] at *
  omega

theorem Kernel.All.of_eq {kernel other : Kernel} {r : Region} {test : Access → Bool} (same : kernel = other)
    (holds : other.All r test) : kernel.All r test := same ▸ holds

theorem Kernel.All.of_empty {kernel : Kernel} {r : Region} {test : Access → Bool} (empty : r.length ≤ 0) :
    kernel.All r test := fun _ inside => absurd inside.1 (by have := inside.2; omega)

theorem Kernel.All.weaken {kernel : Kernel} {r : Region} {test weaker : Access → Bool} (holds : kernel.All r test)
    (implies : [Access.unmapped, .protNone, .readOnly, .readExec, .readWrite].all (fun a => !test a || weaker a) = true) :
    kernel.All r weaker := by
  intro address inside
  have := holds address inside
  cases h : kernel.access address <;> simp_all

theorem Kernel.All.setAccess_both {kernel : Kernel} {r : Region} {pointer : BitVec 64} {size : Nat}
    {access : Access} {test : Access → Bool} (allowed : test access = true) (holds : kernel.All r test) :
    (kernel.setAccess pointer size access).All r test := by
  intro address within
  simp only [Kernel.setAccess]
  split
  · exact allowed
  · exact holds address within

theorem Kernel.All.setAccess_inside {kernel : Kernel} {q r : Region} {pointer : BitVec 64} {size : Nat}
    {access : Access} {test : Access → Bool} (placed : q.Has pointer size) (fills : q.length ≤ size)
    (inside : Region.Inside r q) (allowed : test access = true) : (kernel.setAccess pointer size access).All r test := by
  intro address within
  have := placed.start
  have := placed.finish
  simp only [Region.Contains, Region.Inside] at within inside
  simp only [Kernel.setAccess, show pointer.toNat ≤ address.toNat ∧ address.toNat < pointer.toNat + size by omega,
    and_self, ↓reduceIte, allowed]

theorem Kernel.All.setAccess_apart {kernel : Kernel} {q r : Region} {pointer : BitVec 64} {size : Nat}
    {access : Access} {test : Access → Bool} (placed : q.Has pointer size) (apart : r.Apart q)
    (holds : kernel.All r test) : (kernel.setAccess pointer size access).All r test := by
  intro address within
  have := placed.start
  have := placed.finish
  simp only [Region.Contains, Region.Apart] at within apart
  simp only [Kernel.setAccess, show ¬(pointer.toNat ≤ address.toNat ∧ address.toNat < pointer.toNat + size) by omega,
    ↓reduceIte]
  exact holds address within

theorem Kernel.All.setBreak {kernel : Kernel} {r : Region} {test : Access → Bool} {target : BitVec 64}
    (holds : kernel.All r test) : (kernel.setBreak target).All r test := holds

@[rivet] theorem Kernel.setAccess_overwrite (kernel : Kernel) (pointer : BitVec 64) (size : Nat) (first second : Access) :
    (kernel.setAccess pointer size first).setAccess pointer size second = kernel.setAccess pointer size second := by
  simp only [Kernel.setAccess]
  congr 1
  funext address
  split <;> rfl

theorem Kernel.setAccess_same {kernel : Kernel} {q : Region} {pointer : BitVec 64} {size : Nat} {access : Access}
    (placed : q.Has pointer size) (same : kernel.All q (· == access)) :
    kernel.setAccess pointer size access = kernel := by
  have := placed.start
  have := placed.finish
  simp only [Kernel.setAccess]
  congr 1
  funext address
  split
  · next inside => exact (beq_iff_eq.mp (same address (by simp only [Region.Contains]; omega))).symm
  · rfl

theorem Kernel.All.permits {kernel : Kernel} {r : Region} {test : Access → Bool} {pointer : BitVec 64} {size : Nat}
    (holds : kernel.All r test) (placed : r.Has pointer size) : permits kernel test pointer size = true := by
  rw [permits_iff]
  have := r.fits
  have := placed.start
  have := placed.finish
  exact ⟨by omega, fun address low high => holds address ⟨by omega, by omega⟩⟩

@[rivet] theorem Kernel.setAccess_breakStart (kernel : Kernel) (base : BitVec 64) (length : Nat) (access : Access) :
    (kernel.setAccess base length access).breakStart = kernel.breakStart := rfl
@[rivet] theorem Kernel.setAccess_programBreak (kernel : Kernel) (base : BitVec 64) (length : Nat) (access : Access) :
    (kernel.setAccess base length access).programBreak = kernel.programBreak := rfl
@[rivet] theorem Kernel.setAccess_tid (kernel : Kernel) (base : BitVec 64) (length : Nat) (access : Access) :
    (kernel.setAccess base length access).tid = kernel.tid := rfl
@[rivet] theorem Kernel.setBreak_breakStart (kernel : Kernel) (target : BitVec 64) :
    (kernel.setBreak target).breakStart = kernel.breakStart := rfl
@[rivet] theorem Kernel.setBreak_programBreak (kernel : Kernel) (target : BitVec 64) :
    (kernel.setBreak target).programBreak = target := rfl
@[rivet] theorem Kernel.setBreak_tid (kernel : Kernel) (target : BitVec 64) :
    (kernel.setBreak target).tid = kernel.tid := rfl

@[rivet] theorem Access.ofProtection_none : Access.ofProtection 0#64 = some .protNone := rfl
@[rivet] theorem Access.ofProtection_read : Access.ofProtection 1#64 = some .readOnly := rfl
@[rivet] theorem Access.ofProtection_readWrite : Access.ofProtection 3#64 = some .readWrite := rfl

namespace Region.Same

theorem storeBytes_fills {r : Region} {pointer : BitVec 64} {size : Nat}
    (placed : r.Has pointer size) (fills : r.length ≤ size) (memory bytes : Memory) :
    r.Same bytes (memory.storeBytes pointer size bytes) := by
  have := placed.start
  have := placed.finish
  exact Rivet.Region.Same.storeBytes_inside (by omega) (by omega)

theorem storeBytes_away {r other : Region} {pointer : BitVec 64} {size : Nat}
    (placed : other.Has pointer size) (apart : r.Apart other) (memory bytes : Memory) :
    r.Same memory (memory.storeBytes pointer size bytes) := by
  have := placed.start
  have := placed.finish
  unfold Region.Apart at apart
  exact Rivet.Region.Same.storeBytes_apart (by omega)

theorem refl {r : Region} {memory : Memory} : r.Same memory memory := fun _ _ => rfl

theorem symm {r : Region} {earlier later : Memory} (same : r.Same earlier later) :
    r.Same later earlier := fun address inside => (same address inside).symm

theorem trans {r : Region} {first second third : Memory} (one : r.Same first second) (two : r.Same second third) :
    r.Same first third := fun address inside => (one address inside).trans (two address inside)

theorem inside {inner outer : Region} {earlier later : Memory} (same : outer.Same earlier later)
    (sub : Region.Inside inner outer) : inner.Same earlier later :=
  fun address h => same address ⟨Nat.le_trans sub.1 h.1, Nat.le_trans h.2 sub.2⟩

theorem of_eq {r : Region} {earlier middle later : Memory} (same : later = middle)
    (rest : r.Same earlier middle) : r.Same earlier later := same ▸ rest

end Region.Same

def Changes.Same (c : Changes) (start : Kernel) (later earlier : Memory) : Prop :=
  ∀ address, c.Keeps start address →
    (∀ r ∈ c.memory, ¬ r.Contains address) → later address = earlier address

def Changes.SameAccess (c : Changes) (start later : Kernel) : Prop :=
  ∀ address, c.Keeps start address → later.access address = start.access address

-- The block may map, unmap or protect these addresses.
def Changes.Frees (c : Changes) (start : Kernel) (r : Region) : Prop :=
  ∀ address, r.Contains address → ¬ c.Keeps start address

def Changes.Covers (c : Changes) (start : Kernel) (r : Region) : Prop :=
  ∀ address, r.Contains address →
    (∃ listed ∈ c.memory, listed.Contains address) ∨ ¬ c.Keeps start address

theorem Region.Inside.contains {a b : Region} (inside : Region.Inside a b) {address : BitVec 64} (within : a.Contains address) :
    b.Contains address :=
  ⟨Nat.le_trans inside.1 within.1, Nat.lt_of_lt_of_le within.2 inside.2⟩

namespace Changes.Frees

theorem inside {c : Changes} {start : Kernel} {a b : Region} (member : b ∈ c.remapped) (inside : Region.Inside a b) :
    Changes.Frees c start a :=
  fun _ within keeps => keeps.2 b member (inside.contains within)

theorem of_empty {c : Changes} {start : Kernel} {r : Region} (empty : r.length ≤ 0) : Changes.Frees c start r :=
  fun _ inside => absurd inside.1 (by have := inside.2; omega)

theorem of_unmapped {c : Changes} {start kernel : Kernel} {r : Region} (changed : c.kernel.isSome = true)
    (same : Changes.SameAccess c start kernel) (fresh : kernel.Unmapped r) : Changes.Frees c start r := by
  intro address inside keeps
  have := fresh address inside
  have mapped := keeps.1 changed
  rw [same address keeps] at this
  cases h : start.access address <;> simp_all [Access.mapped]

theorem unmapped {start : Kernel} {r : Region} (frees : Changes.Frees { kernel := some [] } start r) : start.Unmapped r := by
  intro address inside
  cases h : start.access address <;> first
    | rfl
    | exact (frees address inside ⟨fun _ => by rw [h]; rfl, nofun⟩).elim

end Changes.Frees

namespace Changes.Covers

theorem inside {c : Changes} {start : Kernel} {a b : Region} (member : b ∈ c.memory) (inside : Region.Inside a b) :
    Changes.Covers c start a :=
  fun _ within => .inl ⟨b, member, inside.contains within⟩

theorem of_empty {c : Changes} {start : Kernel} {r : Region} (empty : r.length ≤ 0) : Changes.Covers c start r :=
  fun _ inside => absurd inside.1 (by have := inside.2; omega)

theorem of_frees {c : Changes} {start : Kernel} {r : Region} (frees : Changes.Frees c start r) :
    Changes.Covers c start r :=
  fun address inside => .inr (frees address inside)

theorem outside {c : Changes} {start : Kernel} {r : Region} {address : BitVec 64} (covers : Changes.Covers c start r)
    (keeps : c.Keeps start address)
    (unlisted : ∀ r ∈ c.memory, ¬ r.Contains address) : ¬ r.Contains address := by
  intro inside
  rcases covers address inside with ⟨listed, member, inside⟩ | frees
  · exact unlisted listed member inside
  · exact frees keeps

end Changes.Covers

namespace Changes.SameAccess

theorem refl {c : Changes} {start : Kernel} : Changes.SameAccess c start start := fun _ _ => rfl

theorem of_eq {c : Changes} {start later middle : Kernel} (same : later = middle) (rest : Changes.SameAccess c start middle) :
    Changes.SameAccess c start later := same ▸ rest

theorem of_kernel (c : Changes) {start later : Kernel} (same : later = start) : Changes.SameAccess c start later :=
  same ▸ refl

theorem setBreak {c : Changes} {start kernel : Kernel} {target : BitVec 64} (rest : Changes.SameAccess c start kernel) :
    Changes.SameAccess c start (kernel.setBreak target) := rest

theorem setAccess {c : Changes} {start kernel : Kernel} {r : Region} {pointer : BitVec 64} {size : Nat} {access : Access}
    (placed : r.Has pointer size) (frees : Changes.Frees c start r) (rest : Changes.SameAccess c start kernel) :
    Changes.SameAccess c start (kernel.setAccess pointer size access) := by
  intro address keeps
  have := placed.start
  have := placed.finish
  exact (ite_eq_right fun written => frees address ⟨by omega, by omega⟩ keeps).trans (rest address keeps)

theorem keeps {c inner : Changes} {start later : Kernel} (changed : c.kernel.isSome = true)
    (same : Changes.SameAccess c start later) (within : ∀ range ∈ inner.remapped, Changes.Frees c start range) {address : BitVec 64} (keeps : c.Keeps start address) :
    inner.Keeps later address :=
  ⟨fun _ => same address keeps ▸ keeps.1 changed, fun range member inside => within range member address inside keeps⟩

theorem nested {c inner : Changes} {t u : MachineState} {start : Kernel} (kept : t.SameExcept u inner)
    (limited : inner.unrestricted = false) (changed : c.kernel.isSome = true)
    (within : ∀ range ∈ inner.remapped, Changes.Frees c start range) (rest : Changes.SameAccess c start u.kernel) : Changes.SameAccess c start t.kernel :=
  fun address keeps => (kept.sameAccess limited address (rest.keeps changed within keeps)).trans (rest address keeps)

end Changes.SameAccess

namespace Changes.Same

theorem refl {c : Changes} {start : Kernel} {memory : Memory} : Changes.Same c start memory memory := fun _ _ _ => rfl

theorem of_eq {c : Changes} {start : Kernel} {later middle earlier : Memory} (same : later = middle)
    (rest : Changes.Same c start middle earlier) : Changes.Same c start later earlier := same ▸ rest

theorem store {c : Changes} {start : Kernel} {memory earlier bytes : Memory} {r : Region} {pointer : BitVec 64} {size : Nat}
    (placed : r.Has pointer size) (covers : Changes.Covers c start r) (rest : Changes.Same c start memory earlier)
    (later : Memory := memory.storeBytes pointer size bytes) (result : later = memory.storeBytes pointer size bytes := by rfl) :
    Changes.Same c start later earlier := by
  subst later
  intro address keeps unlisted
  have := placed.start
  have := placed.finish
  have outside := covers.outside keeps unlisted
  exact (ite_eq_right fun written => outside ⟨by omega, by omega⟩).trans (rest address keeps unlisted)

theorem nested {c inner : Changes} {t u : MachineState} {start : Kernel} {earlier : Memory} (kept : t.SameExcept u inner)
    (limited : inner.unrestricted = false) (within : ∀ range ∈ inner.memory, Changes.Covers c start range)
    (access : inner.kernel = none ∨
      (c.kernel.isSome = true ∧ Changes.SameAccess c start u.kernel) ∧ ∀ range ∈ inner.remapped, Changes.Frees c start range)
    (rest : Changes.Same c start u.memory earlier) : Changes.Same c start t.memory earlier := by
  intro address keeps unlisted
  refine (kept.sameMemory limited address ?_ fun range member =>
    (within range member).outside keeps unlisted).trans (rest address keeps unlisted)
  rcases access with same | ⟨⟨changed, same⟩, frees⟩
  · simp [Changes.Keeps, Changes.remapped, same]
  · exact same.keeps changed frees keeps

end Changes.Same

@[rivet] theorem Memory.storeBytes_zero (memory : Memory) (base : BitVec 64) (bytes : Memory) :
    memory.storeBytes base 0 bytes = memory := by
  funext address
  simp only [Memory.storeBytes, Nat.add_zero]
  split <;> first | omega | rfl

namespace Offset

theorem refl (pointer : BitVec 64) : pointer = pointer + BitVec.ofNat 64 0 := by simp

theorem literal (pointer : BitVec 64) : pointer = 0#64 + BitVec.ofNat 64 pointer.toNat := by simp

theorem add {pointer base : BitVec 64} {offset : Nat} (placed : pointer = base + BitVec.ofNat 64 offset)
    (literal : BitVec 64) : pointer + literal = base + BitVec.ofNat 64 ((offset + literal.toNat) % 2^64) := by
  subst placed
  bv_omega

theorem sub {pointer base : BitVec 64} {offset : Nat} (placed : pointer = base + BitVec.ofNat 64 offset)
    (literal : BitVec 64) : pointer - literal = base + BitVec.ofNat 64 ((offset + (2^64 - literal.toNat)) % 2^64) := by
  subst placed
  bv_omega

theorem between {pointer other base : BitVec 64} {offset otherOffset : Nat}
    (placed : pointer = base + BitVec.ofNat 64 offset) (otherPlaced : other = base + BitVec.ofNat 64 otherOffset)
    (distance : Nat) (same : (otherOffset + distance) % 2^64 = offset % 2^64) :
    pointer = other + BitVec.ofNat 64 distance := by
  subst placed otherPlaced
  bv_omega

end Offset

theorem Region.Has.cover {r : Region} {pointer inner : BitVec 64} {size less distance : Nat}
    (placed : r.Has pointer size) (place : inner = pointer + BitVec.ofNat 64 distance)
    (inside : distance + less ≤ size) (before : distance < size) : r.Has inner less := by
  subst place
  have := r.fits
  have := placed.start
  have := placed.finish
  constructor <;> bv_omega

end Internal

end Rivet
