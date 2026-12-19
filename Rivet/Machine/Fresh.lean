module
public import Rivet.Machine.Flat
import all Rivet.Machine.Memory

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem changePages (xs : List Nat) (f : Nat → Option UserPage → Option UserPage)
    (pages : PageMap) (i : Nat) (unique : xs.Nodup) :
    (xs.foldl (fun t j => t.set j (f j (t.get j))) pages).get i =
      if i ∈ xs then f i (pages.get i) else pages.get i := by
  induction xs generalizing pages with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp unique
    by_cases same : i = j
    · subst i
      simp [ih _ rest,out,Table.get_set']
    simp [ih _ rest,same,Table.get_set']

def freshPages (p : PageRange) (prot : U64) (x : MmState) : PageMap :=
  (setPageState p [.inTransition] .normal
    (setPageState p [.normal] .inTransition (mapFresh p prot x))).pages

theorem freshPages_get (p : PageRange) (prot : U64) (x : MmState) (i : Nat) :
    (freshPages p prot x).get i = if i ∈ p.toList then
       some (mappingOf prot (x.nextFrame + i - p.first) .normal) else x.pages.get i := by
  have nodup : p.toList.Nodup := List.nodup_range' 1
  simp only [freshPages,setPageState,editPages,mapFresh,setForkAdvice,setRightsExact,
    updatePages,updateTotals]
  rw [changePages _ _ _ i nodup,changePages _ _ _ i nodup,
    changePages _ (fun j _ => some (mappingOf prot (x.nextFrame + j - p.first) .normal)) x.pages i nodup]
  split <;> rfl

structure Grant (x : MmState) (p : PageRange) : Prop where
  positive : 0 < p.first
  low : p.stop ≤ userPages - 1
  free : ∀ i, i ∈ p.toList → x.pages.get i = none

variable {X : Context} {s : MachineState} {v : V} {p : PageRange} {x : MmState} {prot : U64}

theorem Grant.address (g : Grant x p) : p.address.toNat = p.first * pageBytes := by
  have h := g.low
  simp only [PageRange.address,inBytes,Bits.ofNat,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold userPages PageRange.stop pageBytes at *
  omega

theorem Grant.inside (g : Grant x p) (a : U64) :
    a.toNat / pageBytes ∈ p.toList ↔
      p.address.toNat ≤ a.toNat ∧ a.toNat < p.address.toNat + p.count * pageBytes := by
  rw [g.address]
  simp only [PageRange.toList,List.mem_range',Nat.one_mul,pageBytes]
  constructor
  · rintro ⟨i,hi,e⟩; omega
  · intro h; exact ⟨a.toNat / 4096 - p.first, by omega, by omega⟩

theorem Grant.region (g : Grant v.kernel.mm p) (h : Flat X s v) (pos : 0 < p.count) :
    ∃ buf, s.kernel.FreshMapping buf p.address (p.count * pageBytes) := by
  have low := g.low
  have first := g.positive
  have addr : BitVec.toNat p.address = p.first * pageBytes := g.address
  unfold PageRange.stop userPages pageBytes at *
  refine ⟨⟨BitVec.toNat p.address,p.count * 4096,by omega⟩,by omega,by omega,by omega,by omega,⟨Nat.le_refl _,Nat.le_refl _⟩,rfl,?_⟩
  intro a inside
  rw [h.absent a (g.free _ ((g.inside a).mpr inside))]
  rfl

theorem fresh_lookup (prot : U64) (x : MmState) (p : PageRange) (k : AccessKind) (la : Nat) :
    (freshPages p prot x).space.lookup k la =
      if la / pageBytes ∈ p.toList then
        let m := mappingOf prot (x.nextFrame + la / pageBytes - p.first) .normal
        if m.promised.allows k then some (m.frame * pageBytes + la % pageBytes) else none
      else x.pages.space.lookup k la := by
  simp only [AddressSpace.lookup,PageMap.space,Table.get_ofFn,freshPages_get]
  split
  · simp only [Option.map_some,Option.filter_some]; split <;> rfl
  rfl

theorem Layout.fresh {mem : Contents}
    (l : Layout X x.pages x.nextFrame mem) (g : Grant x p)
    {kind : Rivet.Access} (allowed : Rivet.Access.ofProtection prot = some kind)
    (perms : rights (freshPages p prot x) = fun a =>
      if a.toNat / pageBytes ∈ p.toList then kind else rights x.pages a) :
    Layout X (freshPages p prot x) (x.nextFrame + p.count) mem := by
  constructor
  · intro i j m n left right same
    rw [freshPages_get] at left right
    split at left <;> split at right
    · cases left; cases right
      rename_i hi hj
      obtain ⟨u,_,e⟩ := List.mem_range'.mp hi
      obtain ⟨v,_,f⟩ := List.mem_range'.mp hj
      simp only [mappingOf] at same
      omega
    · cases left
      rename_i hi _
      obtain ⟨u,_,e⟩ := List.mem_range'.mp hi
      have := l.bound _ _ right
      simp only [mappingOf] at same
      omega
    · cases right
      rename_i _ hj
      obtain ⟨u,_,e⟩ := List.mem_range'.mp hj
      have := l.bound _ _ left
      simp only [mappingOf] at same
      omega
    exact l.unique _ _ _ _ left right same
  · intro i m hit
    rw [freshPages_get] at hit
    split at hit
    next inside =>
      cases hit
      obtain ⟨u,_,e⟩ := List.mem_range'.mp inside
      simp only [mappingOf]; omega
    exact Nat.lt_of_lt_of_le (l.bound _ _ hit) (Nat.le_add_right ..)
  · exact fun a bound => l.unused a (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) bound)
  · intro a ok
    simp only [perms] at ok
    split at ok
    next inside =>
      have lo := g.low
      obtain ⟨i,hi,e⟩ := List.mem_range'.mp inside
      unfold PageRange.stop taskSize userPages pageBytes at *
      omega
    exact l.low a ok
  intro k a ok
  simp only [perms] at ok
  rw [fresh_lookup]
  split
  next inside =>
    rw [ite_eq_left inside] at ok
    let frame := x.nextFrame + a.toNat / pageBytes - p.first
    have ready : (mappingOf prot frame .normal).promised.allows k = true ∧
        (∀ b, X.footprint.allows .write b → X.footprint.allows k b) := by
      unfold Rivet.Access.ofProtection at allowed
      split at allowed
      · cases allowed
        cases k <;> contradiction
      next h =>
        split at allowed
        · cases allowed
          next eq =>
            rw [beq_iff_eq.mp eq]
            cases k <;> first | contradiction | exact ⟨rfl,fun _ h => h.1⟩
        split at allowed
        · cases allowed
          next eq =>
            rw [beq_iff_eq.mp eq]
            cases k <;> first | contradiction | exact ⟨rfl,fun _ h => h.1⟩ | exact ⟨rfl,fun _ h => h⟩
        contradiction
    simp only [← show frame = x.nextFrame + a.toNat / pageBytes - p.first from rfl,ready.1,↓reduceIte]
    have floor : x.nextFrame * pageBytes ≤ frame * pageBytes + a.toNat % pageBytes := by
      obtain ⟨i,hi,e⟩ := List.mem_range'.mp inside
      unfold frame pageBytes at *
      omega
    exact ⟨_,rfl,ready.2 _ (l.unused _ floor).2⟩
  next out =>
    rw [ite_eq_right out] at ok
    exact l.owned k a ok

theorem Flat.fresh (l : Flat X s v) (g : Grant v.kernel.mm p)
    {kind : Rivet.Access} (allowed : Rivet.Access.ofProtection prot = some kind)
    {y : State} (pages : y.pages = freshPages p prot v.kernel.mm)
    (next : y.nextFrame = v.kernel.nextFrame + p.count) :
    Flat X {s with kernel := s.kernel.setAccess p.address (p.count * pageBytes) kind
                   memory := s.memory.storeBytes p.address (p.count * pageBytes) (fun _ => 0)}
      {v with kernel := y} := by
  have perms : rights (freshPages p prot v.kernel.mm) = fun a =>
      if a.toNat / pageBytes ∈ p.toList then kind else rights v.kernel.pages a := by
    funext a
    simp only [rights,PageMap.space,Table.get_ofFn,freshPages_get]
    split
    · unfold Rivet.Access.ofProtection at allowed
      split at allowed
      · next h => cases allowed; rw [beq_iff_eq.mp h]; rfl
      split at allowed
      · next h => cases allowed; rw [beq_iff_eq.mp h]; rfl
      split at allowed
      · next h => cases allowed; rw [beq_iff_eq.mp h]; rfl
      contradiction
    rfl
  constructor
  · change Layout X y.pages y.nextFrame v.mem
    rw [pages,next]
    exact l.toLayout.fresh g allowed perms
  · change (s.kernel.setAccess _ _ _).access = rights y.pages
    funext a
    simp only [pages,perms,Kernel.setAccess,l.permissions,g.inside]
  · change s.memory.storeBytes _ _ _ = bytesAtAddress y.pages v.mem
    funext a
    simp only [pages,Memory.storeBytes,l.contents,bytesAtAddress,PageMap.space,Table.get_ofFn,
      freshPages_get,← g.inside]
    split
    next inside =>
      obtain ⟨i,hi,e⟩ := List.mem_range'.mp inside
      simp only [Option.map_some,UserPage.promised,mappingOf]
      rw [(l.unused _ (by simp only [Bits.toNat,pageBytes] at *; omega)).1]
      rfl
    rfl

end Rivet.Internal
