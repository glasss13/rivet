module
public import Rivet.Machine.Pieces
public import X86Proof.Proofs.Linear

@[expose] public section
namespace X86.User.WpEnv
open Prog Physical
variable {s : WpEnv} {x : InstrState} {α : Type} {kind : AccessKind}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem Wp.anyBool {Q} (k : ∀ b, Q b x) : s.Wp Prog.anyBool x Q :=
  ⟨trivial,fun i _ => k (i != 0)⟩

theorem Wp.query {la : U64} {a : PAddr} {f : Translation → Prog α} {Q}
    (saved : Plain x.saved.user) (low : la.toNat < 2 ^ 47) (found : s.space.lookup kind la.toNat = some a)
    (ok : s.Wp (f (.ok a)) x Q)
    (fault : ∀ cause, s.Wp (f (.pageFault cause)) {x with delayed := true} Q) :
    s.Wp (.ask (.translate la ⟨kind,.user,.b64⟩) f) x Q := by
  have shadow : Access.isShadow ⟨kind, .user, .b64⟩ = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  refine ⟨?_,?_,fault,fun _ beyond => nomatch found.symm.trans beyond.refused⟩
  · simp [Req.Modelled,shadow,saved.keys,canonical_low low,Access.isUser]
  · rw [AddressSpace.translate,found]
    exact ok

theorem Wp.both {p q : U64} {a b : PAddr} {m n Q}
    (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (l : p.toNat < 2 ^ 47) (r : q.toNat < 2 ^ 47)
    (left : s.space.lookup kind p.toNat = some a) (right : s.space.lookup kind q.toNat = some b)
    (k : Q [List.range' a m,List.range' b n] x) :
    s.Wp (interleaveAll [locateInPage p m ⟨kind,.user,.b64⟩,
      locateInPage q n ⟨kind,.user,.b64⟩]) x Q := by
  have first := fun c => restarts p ⟨kind,.user,.b64⟩ c (by rw [left]; rfl)
  have second := fun c => restarts q ⟨kind,.user,.b64⟩ c (by rw [right]; rfl)
  unfold locateInPage Physical.translate
  rw [wrap64,wrap64]
  simp only [Prog.request,Bind.bind,Prog.bind,pure,interleaveAll,interleave,overtake]
  refine .bind (.bind (.anyBool fun c => ?_))
  cases c
  · refine .query saved l left ?_ (fun cause => ?_)
    · refine .query saved r right k (fun cause => second cause)
    · simp only [Prog.bind,interleave,overtake,Bind.bind]
      refine .bind (.anyBool fun b => ?_)
      cases b
      · exact first cause
      · refine .query saved r right (first cause) (fun c => ?_)
        simp only [Prog.bind,interleave,overtake,Bind.bind]
        refine .bind (.anyBool fun b => ?_)
        cases b
        · exact first cause
        · exact second c
  · refine .query saved r right ?_ (fun c => ?_)
    · exact .query saved l left k first
    · simp only [Prog.bind,interleave,overtake,Bind.bind]
      refine .bind (.anyBool fun b => ?_)
      cases b
      · refine .query saved l left (second c) (fun cause => ?_)
        simp only [Prog.bind,interleave,overtake,Bind.bind]
        refine .bind (.anyBool fun b => ?_)
        cases b
        · exact first cause
        · exact second c
      · exact second c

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

theorem Wp.pages {p q : U64} {a b : PAddr} {m n Q d}
    (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (l : p.toNat < 2 ^ 47) (r : q.toNat < 2 ^ 47)
    (left : s.space.lookup kind p.toNat = some a) (right : s.space.lookup kind q.toNat = some b)
    (k : Q [List.range' a m,List.range' b n] x) :
    s.Wp (parAll d [locateInPage p m ⟨kind,.user,.b64⟩,
      locateInPage q n ⟨kind,.user,.b64⟩]) x Q := by
  unfold parAll
  refine .bind (.choice fun c => ?_)
  cases c
  · exact .bind (.bind (.translate saved l left restarts
      (.bind (.bind (.bind (.translate saved r right restarts k))))))
  · exact .both saved restarts l r left right k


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

theorem Wp.locateWord {Q n} (bound : 0 < n ∧ n ≤ 16) (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (low : la.toNat + n ≤ 2^47)
    (k : Q (s.space.loc kind la.toNat n) x) :
    s.Wp (Physical.locate la n ⟨kind,.user,.b64⟩) x Q := by
  have l : la.toNat < 2^47 := by omega
  rw [Physical.locate]
  dsimp only
  by_cases page : la.toNat % pageBytes + n ≤ pageBytes
  · have ⟨a,found,_⟩ := held.at (k := 0) (by omega)
    rw [Nat.add_zero] at found
    have one : s.Wp (locateInPage la n ⟨kind,.user,.b64⟩) x Q := by
      rw [inPage found page] at k
      exact .bind (.translate saved l found restarts k)
    rw [show min n (pageBytes - la.toNat % pageBytes) = n by omega,ite_eq_left (by simp),locateLines]
    dsimp only
    split
    · exact one
    · refine .bind (.choice fun c => ?_)
      cases c
      · exact one
      · let m := lineBytes - la.toNat % lineBytes
        have short : m < n := by unfold m; simp only [leb_iff] at *; omega
        obtain ⟨a,b,r,left,right,eq⟩ := parts held size low m short
          (by omega) (by unfold pageBytes at *; omega)
        rw [eq] at k
        exact .bind (.bind (.translate saved l left restarts
          (.bind (.bind (.translate saved r right restarts k)))))
  · let m := pageBytes - la.toNat % pageBytes
    have short : m < n := by unfold m; omega
    obtain ⟨a,b,r,left,right,eq⟩ := parts held size low m short
      (by unfold m pageBytes; omega) (by unfold m pageBytes; omega)
    rw [eq] at k
    rw [show min n (pageBytes - la.toNat % pageBytes) = m by unfold m; omega,
      ite_eq_right (by simp; omega), show (n-m-1)/pageBytes+1 = 1 by unfold pageBytes; omega,
      show List.range 1 = [0] by rfl, List.map_cons,List.map_nil,Nat.mul_zero,Nat.add_zero,List.map_cons,List.map_nil,
      show min pageBytes (n-m) = n-m by unfold pageBytes; omega,retried]
    refine .bind (.bind (.pages saved restarts l r left right (.bind (.choice fun c => ?_))))
    cases c
    · change Q [List.range' a m,List.range' b (n-m)].flatten x
      simpa using k
    · refine .pages saved restarts l r left right ?_
      change Q [List.range' a m,List.range' b (n-m)].flatten x
      simpa using k

end X86.User.WpEnv
