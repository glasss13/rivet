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
  below : base.toNat + size ≤ 0x7ffffffff000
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

namespace Internal

def Unchanged {α : Type} (set : BitVec 64 → Prop) (earlier later : BitVec 64 → α) : Prop :=
  ∀ address, set address → earlier address = later address

def Misses (set : BitVec 64 → Prop) (r : Region) : Prop := ∀ address, set address → ¬ r.Contains address

def Mapped (set : BitVec 64 → Prop) (kernel : Kernel) : Prop := ∀ address, set address → (kernel.access address).mapped = true

namespace Unchanged

theorem of_eq {α : Type} {set : BitVec 64 → Prop} {earlier later : BitVec 64 → α} (same : later = earlier) :
    Unchanged set earlier later := fun _ _ => same ▸ rfl

theorem symm {α : Type} {set : BitVec 64 → Prop} {earlier later : BitVec 64 → α} (same : Unchanged set earlier later) :
    Unchanged set later earlier := fun address inside => (same address inside).symm

theorem trans {α : Type} {set : BitVec 64 → Prop} {first second third : BitVec 64 → α} (one : Unchanged set first second)
    (two : Unchanged set second third) : Unchanged set first third :=
  fun address inside => (one address inside).trans (two address inside)

theorem write {α : Type} {set : BitVec 64 → Prop} {earlier written later : BitVec 64 → α} {r : Region} {pointer : BitVec 64}
    {size : Nat} (placed : r.Has pointer size) (misses : Misses set r) (result : later = fun address =>
      if pointer.toNat ≤ address.toNat ∧ address.toNat < pointer.toNat + size then written address else earlier address) :
    Unchanged set earlier later := by
  intro address inside
  have := placed.start
  have := placed.finish
  exact ((congrFun result address).trans (ite_eq_right fun within => misses address inside ⟨by omega, by omega⟩)).symm

theorem call {set : BitVec 64 → Prop} {t u : MachineState} {c : Changes} (kept : t.SameExcept u c) (limited : c.unrestricted = false)
    (keeps : ∀ address, set address → c.KeepsMapping u.kernel address) (misses : ∀ r ∈ c.memory, Misses set r) :
    Unchanged set u.memory t.memory :=
  fun address inside => (kept.sameMemory limited address ⟨keeps address inside, fun r member => misses r member address inside⟩).symm

theorem callAccess {set : BitVec 64 → Prop} {t u : MachineState} {c : Changes} (kept : t.SameExcept u c)
    (limited : c.unrestricted = false) (keeps : ∀ address, set address → c.KeepsMapping u.kernel address) :
    Unchanged set u.kernel.access t.kernel.access :=
  fun address inside => (kept.sameAccess limited address (keeps address inside)).symm

end Unchanged

theorem Misses.of_apart {r other : Region} (apart : r.Apart other) : Misses r.Contains other := by
  intro address inside
  unfold Region.Apart at apart
  unfold Region.Contains at *
  omega

theorem Misses.of_empty {set : BitVec 64 → Prop} {r : Region} (empty : r.length ≤ 0) : Misses set r :=
  fun _ _ inside => absurd inside.1 (by have := inside.2; omega)

theorem Misses.fresh {set : BitVec 64 → Prop} {kernel : Kernel} {r : Region} (mapped : Mapped set kernel)
    (unmapped : kernel.Unmapped r) : Misses set r := by
  intro address inside within
  have := mapped address inside
  have := unmapped address within
  cases h : kernel.access address <;> simp_all [Access.mapped]

theorem Changes.KeepsMapping.of_none {set : BitVec 64 → Prop} {c : Changes} {kernel : Kernel} (same : c.kernel = none)
    (address : BitVec 64) (_ : set address) : c.KeepsMapping kernel address := by
  simp [Changes.KeepsMapping, Changes.remapped, same]

theorem Changes.KeepsMapping.of_mapped {set : BitVec 64 → Prop} {c : Changes} {kernel : Kernel} (mapped : Mapped set kernel)
    (misses : ∀ r ∈ c.remapped, Misses set r) (address : BitVec 64) (inside : set address) : c.KeepsMapping kernel address :=
  ⟨fun _ => mapped address inside, fun r member => misses r member address inside⟩

end Internal

theorem MachineState.SameExcept.sameOn {t s : MachineState} {c : Changes} (kept : t.SameExcept s c) (r : Region)
    (misses : ∀ other ∈ c.memory, r.Apart other) (limited : c.unrestricted = false := by rfl) (same : c.kernel = none := by rfl) :
    r.Same s.memory t.memory :=
  Internal.Unchanged.call kept limited (Internal.Changes.KeepsMapping.of_none same) fun other member => .of_apart (misses other member)

theorem MachineState.SameExcept.sameOnMapped {t s : MachineState} {c : Changes} (kept : t.SameExcept s c) (r : Region)
    (misses : ∀ other ∈ c.memory, r.Apart other) (mapped : s.kernel.All r Access.mapped)
    (stays : ∀ other ∈ c.remapped, r.Apart other) (limited : c.unrestricted = false := by rfl) :
    r.Same s.memory t.memory :=
  Internal.Unchanged.call kept limited
    (Internal.Changes.KeepsMapping.of_mapped mapped fun other member => .of_apart (stays other member))
    fun other member => .of_apart (misses other member)

theorem Region.Apart.symm {first second : Region} (apart : first.Apart second) : second.Apart first := by
  unfold Region.Apart at *
  omega

namespace Internal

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

theorem Kernel.All.of_unchanged {earlier later : Kernel} {r : Region} {test : Access → Bool}
    (same : Unchanged r.Contains earlier.access later.access) (holds : earlier.All r test) : later.All r test :=
  fun address inside => same address inside ▸ holds address inside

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
theorem Kernel.setBreak_access (kernel : Kernel) (target : BitVec 64) :
    (kernel.setBreak target).access = kernel.access := rfl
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

theorem refl {r : Region} {memory : Memory} : r.Same memory memory := fun _ _ => rfl

theorem symm {r : Region} {earlier later : Memory} (same : r.Same earlier later) :
    r.Same later earlier := fun address inside => (same address inside).symm

theorem trans {r : Region} {first second third : Memory} (one : r.Same first second) (two : r.Same second third) :
    r.Same first third := fun address inside => (one address inside).trans (two address inside)

theorem inside {inner outer : Region} {earlier later : Memory} (same : outer.Same earlier later)
    (sub : Region.Inside inner outer) : inner.Same earlier later :=
  fun address h => same address ⟨Nat.le_trans sub.1 h.1, Nat.le_trans h.2 sub.2⟩

end Region.Same

theorem Region.Inside.misses {set : BitVec 64 → Prop} {a b : Region} (inside : Region.Inside a b) (misses : Misses set b) :
    Misses set a :=
  fun address member within => misses address member ⟨Nat.le_trans inside.1 within.1, Nat.lt_of_lt_of_le within.2 inside.2⟩

namespace Changes

theorem KeepsMapping.misses {c : Changes} {start : Kernel} {r : Region} (listed : r ∈ c.remapped) :
    Misses (c.KeepsMapping start) r := fun _ keeps => keeps.2 r listed

theorem KeepsMapping.mapped {c : Changes} {start kernel : Kernel} (changed : c.kernel.isSome = true)
    (same : Unchanged (c.KeepsMapping start) start.access kernel.access) : Mapped (c.KeepsMapping start) kernel :=
  fun address keeps => same address keeps ▸ keeps.1 changed

theorem Untouched.misses {c : Changes} {start : Kernel} {r : Region} (listed : r ∈ c.memory) :
    Misses (c.Untouched start) r := fun _ untouched => untouched.2 r listed

theorem Untouched.misses_of_keeps {c : Changes} {start : Kernel} {r : Region} (misses : Misses (c.KeepsMapping start) r) :
    Misses (c.Untouched start) r := fun address untouched => misses address untouched.1

theorem Untouched.mapped {c : Changes} {start kernel : Kernel} (mapped : Mapped (c.KeepsMapping start) kernel) :
    Mapped (c.Untouched start) kernel := fun address untouched => mapped address untouched.1

theorem unmapped {start : Kernel} {r : Region} (misses : Misses (({ kernel := some [] } : Changes).KeepsMapping start) r) :
    start.Unmapped r := by
  intro address inside
  cases h : start.access address <;> first
    | rfl
    | exact (misses address ⟨fun _ => by rw [h]; rfl, nofun⟩ inside).elim

end Changes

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
