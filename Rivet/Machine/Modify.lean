module
public import Rivet.Machine.String
import Rivet.Machine.Refinement

@[expose] public section
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {x : InstrState} {r : Regs} {p : U64} {addr : Address} {n : Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem Runs.readWrite {v : Bits (8*n)}
    (read : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat v.toBytes)
    {Q} (k : Q v r x) :
    s.Runs (Sem.load (8*n) (s.space.loc .write p.toNat v.toBytes.length)) r x Q := by
  refine .bind (.done rfl (.lift (.readAll ?_ (fun _ h => (held.allows h).1) ?_)))
  · intro a inside
    obtain ⟨i,within,found⟩ := AddressSpace.mem_loc inside
    obtain ⟨b,e,_⟩ := read.at within
    cases AddressSpace.address_unique found e
    exact ⟨_,e⟩
  rw [Contents.read,held.values,ofBytes_toBytes]
  exact k

theorem Runs.overwrite {v : Bits (8*n)}
    (small : 0 < n ∧ n ≤ 8)
    (plain : Plain x.saved.user) (rst : s.Restarts x) (o : Ordinary s.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : effectiveAddress addr s.env r = .ret (p,r))
    (low : p.toNat + n ≤ 2^47) (apart : s.space.Apart)
    (read : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat v.toBytes)
    {f : Bits (8*n) → Bits (8*n)} {Q}
    (k : Q v r {x with mem := s.space.store x.mem p.toNat (f v).toBytes}) :
    s.Runs (modifyMem .unlocked addr f) r x Q := by
  let loc := s.space.loc .write p.toNat v.toBytes.length
  have size : v.toBytes.length = 8*n / 8 := length_toBytes v
  have locates {P : Loc → Regs → InstrState → Prop} (h : P loc r x) :
      s.Runs (locateMem addr (8*n/8) .write) r x P :=
    .bind (.done ptr (.slot (by omega) o plain rst held size (by omega) (Names.flat flat) h))
  have finish {P : Unit → Regs → InstrState → Prop}
      (h : P () r {x with mem := s.space.store x.mem p.toNat (f v).toBytes}) :
      s.Runs (Sem.store loc (f v)) r x P := by
    have len : loc.length = 8*n/8 :=
      (List.length_map (f := x.mem.get) (as := loc)).symm.trans ((congrArg List.length held.values).trans size)
    have zip : loc.place (f v) = loc.zip (f v).toBytes := by
      apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,len]
    rw [AddressSpace.store,length_toBytes,← size,← zip] at h
    exact .bind (.done rfl (.lift (.writeAll (by omega) (uniqueLoc apart) permits_loc held.writes h)))
  refine .bind (locates (.bind (.readWrite read held (.bind ?_))))
  refine .lift (.choice fun b => ?_)
  cases b
  · refine .bind (.done rfl (.bind (finish ?_))); exact k
  refine .bind (locates (.bind (finish ?_))); exact k

theorem Wp.attempt {α} {t : Prog α} {Q : Sum Exception α → InstrState → Prop}
    (h : Wp {s with onFault := fun e y => Q (.inl e) y} t x (fun a y => Q (.inr a) y)) :
    s.Wp t.attempt x Q := by
  induction t generalizing x with
  | ret => exact h
  | exit e => cases e <;> exact h
  | ask q k ih => exact ⟨h.1,h.2.mono fun a y h => ih a h⟩

theorem Runs.beforeFault {m : Sem Unit} {keep : Sem Unit} {Q}
    (run : ∀ E, (∀ e y, s.Runs (do keep; Sem.raise e) r y Q → E e y) →
      ∀ P, P () r x → Runs {s with onFault := E} m r x P)
    (k : Q () r x) : s.Runs (Sem.beforeFault m keep) r x Q := by
  unfold Sem.beforeFault Sem.onFault Sem.attempt
  refine .bind (.bind (.done rfl (.lift (.attempt ?_))))
  refine .bind ?_
  refine Wp.bind ?_
  refine Wp.mono (run _ (fun e y h => h) (fun _ t z => t = r ∧ z = x) ⟨rfl,rfl⟩) ?_
  rintro ⟨⟨⟩,_⟩ _ ⟨rfl,rfl⟩
  exact k

theorem Runs.earlyFlags {v : Bits (8*n)}
    (small : 0 < n ∧ n ≤ 8)
    (saved : Ordinary s.config x.saved) (rst : s.Restarts x) (o : Ordinary s.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : effectiveAddress addr s.env r = .ret (p,r))
    (low : p.toNat + n ≤ 2^47)
    (read : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat v.toBytes)
    {flags : Bits (8*n) → Sem Unit} {Q}
    (redo : ∀ P : Unit → Regs → InstrState → Prop,
      (∀ f : Flags, s.Restarts {x with saved := {x.saved with flags := f}} →
        P () {r with flags := f} {x with delayed := true}) →
      s.Runs (flags v) r {x with delayed := true} P)
    (k : Q () r x) : s.Runs (memFlagsFirst addr flags .unlocked) r x Q := by
  have size : v.toBytes.length = 8*n/8 := length_toBytes v
  refine .bind (.lift (.choice fun b => ?_))
  cases b
  · exact k
  refine .bind (.bind (.done ptr (.slot (by omega) o saved.user rst held size (by omega) (Names.flat flat) ?_)))
  refine .bind (.readWrite read held (.beforeFault ?_ k))
  intro E fault P ok
  have restart : Restarts {s with onFault := E} x := by
    intro la acc cause granted
    apply fault
    refine .bind (.bind (redo _ ?_))
    intro f permitted
    refine .bind (.done rfl (.bind ?_))
    exact ⟨⟨rfl,⟨saved.hidden,.same _⟩,⟨rfl,rfl,saved.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,
      permitted la acc cause granted⟩
  refine .bind (.bind (.done ptr (.slot (by omega) o saved.user restart held size (by omega) (Names.flat flat) ?_)))
  exact ok

end X86.User.WpEnv
