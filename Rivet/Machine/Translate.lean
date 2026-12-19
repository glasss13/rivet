module
public import Rivet.Machine.Probe

@[expose] public section
namespace X86.User.WpEnv
open Prog Physical
variable {s : WpEnv} {x : InstrState} {α : Type} {kind : AccessKind}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem inPage {space : AddressSpace} {la size a : Nat}
    (found : space.lookup kind la = some a) (fits : la % pageBytes + size ≤ pageBytes) :
    space.loc kind la size = List.range' a size := by
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  have next j (within : j < size) : space.lookup kind (la+j) =
      some (m.frame * pageBytes + la % pageBytes + j) := by
    have page : (la + j) / pageBytes = la / pageBytes := by unfold pageBytes at *; omega
    rw [AddressSpace.lookup, page, mapped, Option.map_some]
    exact congrArg some (by unfold pageBytes PAddr at *; omega)
  rw [AddressSpace.loc,List.range'_eq_map_range,List.filterMap_map,List.range'_eq_map_range,
    ← List.filterMap_eq_map']
  have eq {f g : Nat → Option PAddr} {xs : List Nat} (h : ∀ j ∈ xs, f j = g j) :
      xs.filterMap f = xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), ih (fun i hi => h i (by simp [hi]))]
  exact eq fun j hj => next j (List.mem_range.mp hj)

variable {la : U64} {bytes : List Byte}
theorem parts {n : Nat} (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (low : la.toNat + n ≤ 2^47)
    (i : Nat) (lt : i < n)
    (beginFits : la.toNat % pageBytes + i ≤ pageBytes)
    (endFits : (la.toNat + i) % pageBytes + (n-i) ≤ pageBytes) :
    let q := la + Bits.ofNat 64 i
    ∃ a b, q.toNat < 2^47 ∧ s.space.lookup kind la.toNat = some a ∧
      s.space.lookup kind q.toNat = some b ∧
      s.space.loc kind la.toNat n = List.range' a i ++ List.range' b (n-i) := by
  intro q
  have addr : q.toNat = la.toNat + i := by
    change BitVec.toNat (la + BitVec.ofNat 64 i) = _
    simp only [Bits.toNat] at *
    bv_omega
  have ⟨a, left, _⟩ := held.at (k := 0) (by omega)
  have ⟨b, right, _⟩ := held.at (k := i) (by omega)
  rw [addr]
  refine ⟨a,b,by omega,left,right,?_⟩
  rw [← inPage left beginFits, ← inPage right endFits, AddressSpace.loc, AddressSpace.loc,
    AddressSpace.loc, ← List.filterMap_append,Nat.add_zero,List.range'_append_1,Nat.add_sub_of_le (Nat.le_of_lt lt)]

theorem Probe.locateWord {n} (bound : 0 < n ∧ n ≤ 16) (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (low : la.toNat + n ≤ 2^47) :
    s.Probe x (s.space.loc kind la.toNat n) (Physical.locate la n ⟨kind,.user,.b64⟩) false := by
  have l : la.toNat < 2^47 := by omega
  rw [Physical.locate]
  dsimp only
  by_cases page : la.toNat % pageBytes + n ≤ pageBytes
  · have ⟨a,found,_⟩ := held.at (k := 0) (by omega)
    rw [Nat.add_zero] at found
    have one : s.Probe x (s.space.loc kind la.toNat n) (locateInPage la n ⟨kind,.user,.b64⟩) false := by
      rw [inPage found page]
      exact .page saved restarts l found
    rw [show min n (pageBytes - la.toNat % pageBytes) = n by omega,ite_eq_left (by simp),locateLines]
    dsimp only
    split
    · exact one
    · refine .shows fun c => ?_
      cases c
      · exact one
      · let m := lineBytes - la.toNat % lineBytes
        have short : m < n := by unfold m; simp only [leb_iff] at *; omega
        obtain ⟨a,b,r,left,right,eq⟩ := parts held size low m short
          (by omega) (by unfold pageBytes at *; omega)
        rw [eq]
        refine .bind (.page saved restarts l left) ?_
        exact .bind (.page saved restarts r right) ⟨rfl,rfl⟩
  · let m := pageBytes - la.toNat % pageBytes
    have short : m < n := by unfold m; omega
    obtain ⟨a,b,r,left,right,eq⟩ := parts held size low m short
      (by unfold m pageBytes; omega) (by unfold m pageBytes; omega)
    rw [eq]
    rw [show min n (pageBytes - la.toNat % pageBytes) = m by unfold m; omega,
      ite_eq_right (by simp; omega), show (n-m-1)/pageBytes+1 = 1 by unfold pageBytes; omega,
      show List.range 1 = [0] by rfl, List.map_cons,List.map_nil,Nat.mul_zero,Nat.add_zero,List.map_cons,List.map_nil,
      show min pageBytes (n-m) = n-m by unfold pageBytes; omega,retried]
    have pages {d} : s.Probe x [List.range' a m,List.range' b (n-m)] (parAll d
        [locateInPage la m ⟨kind,.user,.b64⟩,
         locateInPage (la + Bits.ofNat 64 m) (n-m) ⟨kind,.user,.b64⟩]) false :=
      .pages (.page saved restarts l left) (.page saved restarts r right)
    refine .bind (a := [List.range' a m,List.range' b (n-m)]) (.bind pages (.shows fun c => ?_)) ?_
    · cases c
      · exact ⟨rfl,rfl⟩
      · exact pages
    · exact ⟨rfl,by simp⟩

theorem Wp.locateWord {Q n} (bound : 0 < n ∧ n ≤ 16) (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (low : la.toNat + n ≤ 2^47)
    (k : Q (s.space.loc kind la.toNat n) x) :
    s.Wp (Physical.locate la n ⟨kind,.user,.b64⟩) x Q := by
  have h := (Probe.locateWord bound saved restarts held size low).wp k
  rw [Bool.or_false] at h
  exact h

end X86.User.WpEnv
