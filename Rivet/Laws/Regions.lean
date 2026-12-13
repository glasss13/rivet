module
public import Rivet.Laws.Memory
public import Rivet.Laws.Changes
public import Rivet.Laws.SimpSet
import all Rivet.Interpreter.Memory
-- Memory as named regions. A region names a range of addresses. A pointer is placed in a region by
-- `Has`, two regions are `Apart`, and two memories are the `Same` on a region.
@[expose] public section
namespace Rivet

-- `size` bytes at `pointer` lie in the region.
structure Region.Has (r : Region) (pointer : BitVec 64) (size : Nat) : Prop where
  start : r.base ≤ pointer.toNat
  finish : pointer.toNat + size ≤ r.base + r.length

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

-- The `length` bytes of `r` at `pointer`.
@[no_expose] def Region.«at» (r : Region) (pointer : BitVec 64) (length : Nat)
    (placed : r.Has pointer length := by rivet_known) : Region :=
  { base := pointer.toNat, length, fits := by have := r.fits; have := placed.finish; omega }

theorem Region.at_base (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    (r.at pointer length placed).base = pointer.toNat := by
  unfold Region.at; rfl

@[rivet] theorem Region.at_length (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    (r.at pointer length placed).length = length := by
  unfold Region.at; rfl

theorem Region.at_has (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    (r.at pointer length placed).Has pointer length :=
  ⟨Nat.le_of_eq (Region.at_base r pointer length placed).symm,
    Nat.le_of_eq (by rw [Region.at_base, Region.at_length])⟩

/-- A slice that fills its parent names exactly the same region. -/
theorem Region.Has.at_eq_self {r : Region} {p : BitVec 64} {n : Nat}
    (placed : r.Has p n) (full : r.length = n) : r.at p n placed = r := by
  have start : p.toNat = r.base := by
    have := placed.start
    have := placed.finish
    omega
  unfold Region.at
  simp only [start, ← full]

-- The two memories agree on every byte of the region.
def Region.Same (r : Region) (earlier later : Memory) : Prop :=
  ∀ address, r.Contains address → earlier address = later address

/-- Inside a write, memory agrees with the source bytes. Apply this to the exact slice
`r.at pointer size` or to a named region the write fills. See also `Region.Same.storeBytes_apart`. -/
theorem Region.Same.storeBytes_inside {r : Region} {pointer : BitVec 64} {size : Nat}
    (placed : r.Has pointer size) (fills : r.length ≤ size) (memory bytes : Memory) :
    r.Same bytes (memory.storeBytes pointer size bytes) := by
  intro address inside
  have := placed.start
  have := placed.finish
  unfold Region.Contains at inside
  exact (ite_eq_left (show pointer.toNat ≤ address.toNat ∧ address.toNat < pointer.toNat + size by omega)).symm

/-- Apart from a write, memory agrees with the previous memory.
See also `Region.Same.storeBytes_inside`. -/
theorem Region.Same.storeBytes_apart {r other : Region} {pointer : BitVec 64} {size : Nat}
    (placed : other.Has pointer size) (apart : r.Apart other) (memory bytes : Memory) :
    r.Same memory (memory.storeBytes pointer size bytes) := by
  intro address inside
  have := placed.start
  have := placed.finish
  unfold Region.Apart at apart
  unfold Region.Contains at inside
  have away : ¬ (pointer.toNat ≤ address.toNat ∧ address.toNat < pointer.toNat + size) := by omega
  exact (ite_eq_right away).symm

-- Every byte of the region has an access the test allows.
def Kernel.All (kernel : Kernel) (region : Region) (test : Access → Bool) : Prop :=
  ∀ address, region.Contains address → test (kernel.access address) = true

abbrev Kernel.Reads (kernel : Kernel) (region : Region) : Prop := kernel.All region Access.readable
abbrev Kernel.Writes (kernel : Kernel) (region : Region) : Prop := kernel.All region Access.writable
abbrev Kernel.Free (kernel : Kernel) (region : Region) : Prop := kernel.All region (· == .unmapped)

theorem Kernel.Writes.reads {kernel : Kernel} {r : Region} (writes : kernel.Writes r) : kernel.Reads r := by
  intro address inside
  have h := writes address inside
  cases hacc : kernel.access address <;> simp_all [Access.writable, Access.readable]

-- What a successful `mmap` returns: `region`, the `size` bytes from `base`, which were free.
structure Kernel.Mapped (kernel : Kernel) (region : Region) (base : BitVec 64) (size : Nat) : Prop where
  positive : 0 < size
  low : 4096 ≤ base.toNat
  aligned : base.toNat % 4096 = 0
  below : base.toNat + size ≤ 2^63
  placed : region.Has base size
  length : region.length = size
  free : kernel.Free region

theorem Kernel.Free.apart {kernel : Kernel} {free other : Region} {test : Access → Bool}
    (isFree : kernel.Free free) (holds : kernel.All other test)
    (unmapped : test .unmapped = false := by decide) : free.Apart other := by
  have := free.fits
  have := other.fits
  refine Classical.byContradiction fun meet => ?_
  simp only [Region.Apart] at meet
  have inFree : free.Contains (BitVec.ofNat 64 (max free.base other.base)) := by
    simp only [Region.Contains, BitVec.toNat_ofNat]; omega
  have inOther : other.Contains (BitVec.ofNat 64 (max free.base other.base)) := by
    simp only [Region.Contains, BitVec.toNat_ofNat]; omega
  have := isFree _ inFree
  have := holds _ inOther
  simp_all

theorem Region.Has.part {r : Region} {pointer : BitVec 64} {size : Nat} (placed : r.Has pointer size)
    {inner : BitVec 64} {less : Nat} (start : pointer.toNat ≤ inner.toNat)
    (finish : inner.toNat + less ≤ pointer.toNat + size) : r.Has inner less :=
  ⟨by have := placed.start; omega, by have := placed.finish; omega⟩

theorem Region.Same.readSlice {r : Region} {earlier later : Memory} (same : r.Same earlier later) {pointer : BitVec 64}
    {size : Nat} (placed : r.Has pointer size) : Rivet.readSlice earlier pointer size = Rivet.readSlice later pointer size := by
  have := r.fits
  have := placed.start
  have := placed.finish
  refine List.map_congr_left fun offset member => same _ ⟨?_, ?_⟩ <;> rw [List.mem_range] at member <;> bv_omega

-- Laws Rivet's tactics build proofs with. Proofs never name them.
namespace Internal

theorem Region.Apart.symm {first second : Region} (apart : first.Apart second) : second.Apart first := by
  unfold Region.Apart at *
  omega

theorem Region.Apart.of_empty {a b : Region} (empty : a.length ≤ 0) : a.Apart b := by
  unfold Region.Apart
  omega

theorem Region.Has.fits {r : Region} {pointer : BitVec 64} {size : Nat} (placed : r.Has pointer size) :
    pointer.toNat + size ≤ 2^64 := by
  have := r.fits
  have := placed.finish
  omega

-- `inner`'s bytes lie in `outer`.
def Region.Inside (inner outer : Region) : Prop :=
  outer.base ≤ inner.base ∧ inner.base + inner.length ≤ outer.base + outer.length

theorem Region.Inside.refl (r : Region) : Region.Inside r r := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Region.Inside.at (r : Region) (pointer : BitVec 64) (length : Nat) (placed : r.Has pointer length) :
    Region.Inside (r.at pointer length placed) r := by
  have := placed.start
  have := placed.finish
  simp only [Region.Inside, Region.at_base, Region.at_length]; omega

theorem Region.Inside.trans {a b c : Region} (first : Region.Inside a b) (second : Region.Inside b c) :
    Region.Inside a c := by
  simp only [Region.Inside] at *; omega

-- A region covered by the parent also lies in a slice which fills the parent.
theorem Region.Inside.at_of_full_length {inner parent : Region} {pointer : BitVec 64} {size : Nat}
    (placed : parent.Has pointer size) (fills : parent.length ≤ size) (within : Region.Inside inner parent) :
    Region.Inside inner (parent.at pointer size placed) := by
  have := placed.start
  have := placed.finish
  rwa [placed.at_eq_self (by omega)]

-- Two regions that start one expression plus literals apart, as words, compared by their numbers: `b`
-- starts `distance` bytes past `a`. Neither runs past the top of memory, so no wrap is left to ask about.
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

-- `implies` is decided over the five accesses.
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

theorem Kernel.setAccess_overwrite (kernel : Kernel) (pointer : BitVec 64) (size : Nat) (first second : Access) :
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

-- A block leaves alone every byte of a region its change misses.
theorem MachineState.Except.same {t s : MachineState} {c : Changes} (kept : t.Except s c) {r : Region}
    (limited : c.unrestricted = false) (misses : ∀ other ∈ c.memory, r.Apart other) : r.Same s.memory t.memory := by
  intro address inside
  have bound := address.isLt
  have same := kept.sameMemory limited address 1
    (fun other member => by have := misses other member; unfold Region.Apart at this; unfold Region.Contains at inside; omega) (by omega)
  rw [readBytes_one, readBytes_one] at same
  have := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat] at this
  exact Fin.ext (by omega)

-- Two memories that read the same outside a change. `Except.sameMemory` is this of the two states'.
def Changes.Same (c : Changes) (later earlier : Memory) : Prop :=
  ∀ (address : BitVec 64) (size : Nat), c.Misses address.toNat (address.toNat + size) →
    address.toNat + size ≤ 2^64 → readBytes later address size = readBytes earlier address size

-- A region lies inside one the change lists.
def Changes.Covers (c : Changes) (r : Region) : Prop :=
  ∃ listed ∈ c.memory, Region.Inside r listed

theorem Changes.Covers.inside {c : Changes} {a b : Region} (member : b ∈ c.memory) (inside : Region.Inside a b) :
    Changes.Covers c a := ⟨b, member, inside⟩

namespace Changes.Same

theorem refl {c : Changes} {memory : Memory} : Changes.Same c memory memory := fun _ _ _ _ => rfl

theorem of_eq {c : Changes} {later middle earlier : Memory} (same : later = middle) (rest : Changes.Same c middle earlier) :
    Changes.Same c later earlier := same ▸ rest

-- A store placed in a region the change covers.
theorem store {c : Changes} {memory earlier bytes : Memory} {r : Region} {pointer : BitVec 64} {size : Nat}
    (placed : r.Has pointer size) (covers : Changes.Covers c r) (rest : Changes.Same c memory earlier)
    (later : Memory := memory.storeBytes pointer size bytes) (result : later = memory.storeBytes pointer size bytes := by rfl) :
    Changes.Same c later earlier := by
  subst later
  intro address length misses fits
  obtain ⟨listed, member, low, high⟩ := covers
  have := misses _ member
  have := placed.start
  have := placed.finish
  rw [Rivet.readSlice_eq_iff_readBytes.mp (readSlice_storeBytes_apart _ _ (by omega) fits)]
  exact rest address length misses fits

-- A nested block whose change this one covers.
theorem nested {c inner : Changes} {t u : MachineState} {earlier : Memory} (kept : t.Except u inner)
    (limited : inner.unrestricted = false) (within : ∀ range ∈ inner.memory, Changes.Covers c range) (rest : Changes.Same c u.memory earlier) :
    Changes.Same c t.memory earlier := by
  intro address size misses fits
  rw [kept.sameMemory limited address size (fun range member => by
    obtain ⟨listed, listedIn, low, high⟩ := within range member
    have := misses listed listedIn; omega) fits]
  exact rest address size misses fits

end Changes.Same

-- A store of no bytes is no store: a `read` of zero bytes leaves no memory to place.
@[rivet] theorem Memory.storeBytes_zero (memory : Memory) (base : BitVec 64) (bytes : Memory) :
    memory.storeBytes base 0 bytes = memory := by
  funext address
  simp only [Memory.storeBytes, Nat.add_zero]
  split <;> first | omega | rfl

-- A pointer as an expression plus a literal number of bytes, as words: `rsp - 8#64` is `rsp` plus
-- `2^64 - 8`. Two pointers off one expression are then a literal number of bytes apart.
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

-- A place covers the pointers a literal number of bytes past it that stay inside it: `placed.part`,
-- with its two bounds proved by evaluation.
theorem Region.Has.cover {r : Region} {pointer inner : BitVec 64} {size less distance : Nat}
    (placed : r.Has pointer size) (place : inner = pointer + BitVec.ofNat 64 distance)
    (inside : distance + less ≤ size) (positive : 0 < less) : r.Has inner less := by
  subst place
  have := r.fits
  have := placed.start
  have := placed.finish
  constructor <;> bv_omega

end Internal

end Rivet
