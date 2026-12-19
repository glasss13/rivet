module
public import Rivet.Machine.Slots

@[expose] public section
namespace X86.User.WpEnv
open Prog Physical
variable {s : WpEnv} {x : InstrState} {α β : Type}
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem unmapPerm (f : α → β) {us vs : List β} (p : us.Perm vs) {xs : List α} (e : us = xs.map f) :
    ∃ ys : List α, ys.Perm xs ∧ vs = ys.map f := by
  induction p generalizing xs with
  | nil => cases xs <;> simp_all
  | cons b p ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨ys,perm,rfl⟩ := ih h
      exact ⟨_,perm.cons a,rfl⟩
  | swap a b l =>
    cases xs with
    | nil => contradiction
    | cons t xs =>
      cases xs with
      | nil => simp at e
      | cons z xs =>
        simp only [List.map_cons,List.cons.injEq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact ⟨z :: t :: xs,List.Perm.swap t z xs,rfl⟩
  | trans _ _ ih jh =>
    obtain ⟨ys,h,eq⟩ := ih e
    obtain ⟨zs,k,hz⟩ := jh eq
    exact ⟨zs,k.trans h,hz⟩

theorem groupHead (f : Nat → Bool) {start a rest ps} {ys : List Nat}
    (e : groups f start ys = (a,rest) :: ps) : a = start ∧ rest ≠ [] := by
  cases ys
  · contradiction
  rw [groups] at e
  unfold Physical.join at e
  split at e
  · cases e; simp
  split at e <;> cases e <;> simp

variable {space : AddressSpace} {la : U64} {kind : AccessKind} {bytes : List Byte}

def physicalGroup (space : AddressSpace) (kind : AccessKind) (la : Nat) (g : Nat × List Nat) : Piece :=
  ⟨g.1,space.loc kind (la + g.1) g.2.length⟩

theorem groupLocations (f : Nat → Bool) (n : Nat) (offset : Nat)
    (held : PointsTo space s.footprint x.mem kind la.toNat bytes)
    (size : offset + n ≤ bytes.length) (xs : List Nat) (len : xs.length = n) :
    (groups f offset xs).map (physicalGroup space kind la.toNat) =
      (groups f offset (space.loc kind (la.toNat + offset) n)).map (fun g => Piece.mk g.1 g.2) ∧
    ∀ g ∈ groups f offset xs, 0 < g.2.length ∧ g.1 + g.2.length ≤ bytes.length := by
  induction xs generalizing offset n with
  | nil => cases n <;> simp_all [groups,AddressSpace.loc]
  | cons a xs ih =>
    subst n
    obtain ⟨addr,found,_⟩ := held.at (k := offset) (by simp at size; omega)
    simp only [List.length_cons] at size ⊢
    obtain ⟨h,ok⟩ := ih xs.length (offset+1) (by omega) rfl
    rw [AddressSpace.loc_succ found,groups,groups,Nat.add_assoc la.toNat]
    cases e : groups f (offset + 1) xs with
    | nil =>
      rw [e,List.map_nil] at h
      rw [List.map_eq_nil_iff.mp h.symm]
      have zero : ∀ b, space.loc kind b 0 = [] := fun _ => rfl
      simp [Physical.join,physicalGroup,AddressSpace.loc_succ found,zero]
      omega
    | cons pair rest =>
      obtain ⟨i,chunk⟩ := pair
      have ⟨hi,ne⟩ := groupHead f e
      subst i
      rw [e,List.map_cons] at h
      rw [e] at ok
      cases hg : groups f (offset+1) (space.loc kind (la.toNat+(offset+1)) xs.length) with
      | nil => rw [hg] at h; contradiction
      | cons q qs =>
        rw [hg,List.map_cons] at h
        obtain ⟨q,r⟩ := q
        simp only [List.cons.injEq, physicalGroup,Piece.mk.injEq] at h
        obtain ⟨⟨rfl,rfl⟩,tail⟩ := h
        have first := ok _ (.head _)
        simp only [Physical.join]
        split
        · refine ⟨?_,?_⟩
          · simp [physicalGroup,AddressSpace.loc_succ found,tail]; rfl
          intro g mem
          rcases List.mem_cons.mp mem with rfl | mem
          · simp; omega
          exact ok g mem
        · refine ⟨?_,?_⟩
          · simp [physicalGroup,AddressSpace.loc_succ found,tail,Nat.add_assoc]
          intro g mem
          rcases List.mem_cons.mp mem with rfl | mem
          · simp at first ⊢; omega
          exact ok g (.tail _ mem)

theorem Wp.arrangeMap {op : Atomicity} {store : Bool} {gs : List α} {act : α → Prog Piece} {Q}
    (single : op.isSingle = true)
    (k : ∀ hs : List α, hs.Perm gs → Q (hs.map act) x) :
    s.Wp (arrange op store (gs.map act)) x Q := by
  rw [arrange,single,ite_eq_left rfl,shuffle]
  refine .bind ?_
  unfold reorders
  split
  · exact k _ .rfl
  refine .choice fun c => ?_
  cases c
  · exact k _ .rfl
  refine .reorder fun ps perm => ?_
  obtain ⟨hs,h,rfl⟩ := unmapPerm act perm.symm rfl
  exact k hs h

theorem Wp.moveGrain {op : Atomicity} {store : Bool} {skew size : Nat} {Q}
    (move : op = .move ∨ op = .alignedMove) (k : ∀ f, Q f x) :
    s.Wp (grain op store skew size) x Q := by
  rcases move with rfl | rfl
  all_goals refine .bind (.choice fun c => ?_) <;> cases c
  all_goals first
    | refine .bind (.bind (.choice fun _ => k _))
    | refine .bind ?_
      unfold showsIf
      split
      · exact .choice fun _ => k _
      · exact k _

theorem refresh {f : Footprint} {m : Contents} {start : Nat}
    (held : PointsTo space f m kind start bytes) (other : Contents) :
    ∃ bs, PointsTo space f other kind start bs ∧ bs.length = bytes.length := by
  induction bytes generalizing start with
  | nil => exact ⟨_,.nil,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,find,_,perm⟩ := held.head
    obtain ⟨tail,h,eq⟩ := ih held.tail
    exact ⟨_,.cons find rfl perm h,congrArg Nat.succ eq⟩

theorem Wp.widePieces {op : Atomicity} {cpu store d Q}
    (move : op = .move ∨ op = .alignedMove)
    (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 16) (low : la.toNat + 16 ≤ 2^47)
    (k : ∀ (α : Type) (gs : List α) (act : α → Prog Piece) (result : α → Piece),
      (∀ g ∈ gs, ∀ y : InstrState, Plain y.saved.user → s.Restarts y →
        ∀ P : Piece → InstrState → Prop, P (result g) y → s.Wp (act g) y P) →
      ((gs.map result).flatMap indexed).Perm ((s.space.loc kind la.toNat 16).zipIdx 0) →
      Q (gs.map act) x) :
    s.Wp (linearPieces cpu op store d ⟨kind,.user,.b64⟩ la 16) x Q := by
  let acc : Access := ⟨kind,.user,.b64⟩
  let whole : Prog Piece := do return ⟨0,← locate la 16 acc⟩
  let loc := s.space.loc kind la.toNat 16
  have single : op.isSingle = true := by rcases move with rfl | rfl <;> rfl
  have translate {P} (done : P loc x) : s.Wp (locate la 16 acc) x P :=
    .locateWord (by decide) saved restarts held size low done
  have simple : Q [whole] x := by
    refine k Unit [()] (fun _ => whole) (fun _ => ⟨0,loc⟩) ?_ (by simp [indexed,loc])
    intro _ _ y plain rst _ h
    obtain ⟨_,hy,eq⟩ := refresh held y.mem
    exact .bind (.locateWord (by decide) plain rst hy (eq.trans size) low h)
  have early (f : Nat → Bool) : s.Wp
      (arrange op store ((cut f ⟨0,loc⟩).map Prog.ret)) x Q := by
    refine .arrangeMap single fun hs perm => k Piece hs Prog.ret id (fun _ _ _ _ _ _ h => h) ?_
    rw [List.map_id]
    exact (perm.flatMap_right indexed).trans (List.Perm.of_eq (grouped (fun i => f (i-0)) 0 loc))
  have late (f : Nat → Bool) : s.Wp
      (arrange op store ((groups f 0 (List.range 16)).map (locateGroup acc la))) x Q := by
    obtain ⟨eq,valid⟩ := groupLocations f 16 0 held (by omega) (List.range 16) (by simp)
    rw [Nat.add_zero] at eq
    refine .arrangeMap single fun hs perm =>
      k _ hs (locateGroup acc la) (physicalGroup s.space kind la.toNat) ?_ ?_
    · intro g hg y plain rst P post
      have ⟨pos,fit⟩ := valid g (perm.mem_iff.mp hg)
      have start : (la + Bits.ofNat 64 g.1).toNat = la.toNat + g.1 := by
        simp only [Bits.toNat] at *
        bv_omega
      obtain ⟨_,hy,eqy⟩ := refresh held y.mem
      have piece := (hy.drop g.1).take g.2.length
      rw [← start] at piece
      refine .bind (.locateWord ⟨pos,by omega⟩ plain rst piece
        (by simp;omega) (by rw [start];omega) ?_)
      rw [start]
      exact post
    · apply ((perm.map _).flatMap_right indexed).trans
      rw [eq,grouped]
  unfold linearPieces
  refine .bind ?_
  have yes : s.Wp (do
      let delayed ← showsIf d (8 <ᵇ 16)
      let each ← grain op store (lineOffset la.toNat) 16
      if delayed then do
        let _ ← if ← shows .laterFaultFirst then pure [] else locate la 16 acc
        arrange op store ((groups each 0 (List.range 16)).map (locateGroup acc la))
      else do arrange op store ((cut each (← whole)).map .ret)) x Q := by
    refine .bind (.choice fun delayed => .bind (.moveGrain move fun f => ?_))
    cases delayed
    · exact .bind (.bind (translate (early f)))
    refine .bind (.bind (.choice fun c => ?_))
    cases c
    · exact .bind (translate (P := fun _ y => s.Wp (arrange op store ((groups f 0 (List.range 16)).map (locateGroup acc la))) y Q) (late f))
    exact late f
  unfold tears
  split
  · exact simple
  refine .choice fun c => ?_
  cases c
  · exact simple
  exact yes

theorem Wp.mapReads {n : Nat} {gs : List α} {act : α → Prog Piece} {result : α → Piece} {Q}
    (ok : ∀ g ∈ gs, ∀ P : Piece → InstrState → Prop, P (result g) x → s.Wp (act g) x P)
    (allowed : ∀ p ∈ gs.map result, ∀ a ∈ p.loc, (∃ u, s.space.lookup .read u = some a) ∧ s.footprint.stable a)
    (k : ∀ vs : List (Bits n), (∀ z, vs.foldl (· ||| ·) z =
      z ||| gathered x.mem n ((gs.map result).flatMap indexed)) → Q vs x) :
    s.Wp (Prog.mapM (fun p => do loadPiece n (← p)) (gs.map act)) x Q := by
  induction gs generalizing Q with
  | nil => exact k [] (by simp [gathered])
  | cons g gs ih =>
    rw [List.map_cons,Prog.mapM]
    have allow := allowed (result g) (by simp)
    refine .bind (.bind (ok g (.head _) _ (.bind ⟨trivial,.inl ⟨fun a mem => (allow a mem).1,?_⟩⟩)))
    intro seen same
    refine .bind (ih (fun i h => ok i (.tail _ h)) (fun q h => allowed q (.tail _ h)) fun vs h => k (_ :: vs) ?_)
    intro z
    rw [List.foldl_cons,h,List.map_cons,List.flatMap_cons,gatherAppend,← BitVec.or_assoc]
    have eq : (result g).loc.map seen.get = (result g).loc.map x.mem.get :=
      List.map_congr_left fun a mem => same a (allow a mem).2
    rw [indexed,readIndexed,readWide]
    simp only [Contents.read,eq]

theorem Wp.load128 {cpu op Q} {v : Bits 128}
    (move : op = .move ∨ op = .alignedMove)
    (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes) (low : la.toNat + 16 ≤ 2^47)
    (k : Q v x) : s.Wp (loadLinear cpu op ⟨.read,.user,.b64⟩ la 128) x Q := by
  have size : v.toBytes.length = 16 := length_toBytes _
  refine .bind (.widePieces move saved restarts held size low fun α gs act result ok perm =>
    .bind (.mapReads (fun g hg => ok g hg x saved restarts) ?_ fun vs eq => ?_))
  · intro p hp a ha
    obtain ⟨i,h,e⟩ := List.getElem_of_mem ha
    have inside : (a,p.offset+i) ∈ p.loc.zipIdx p.offset := by
      exact List.mem_iff_getElem.mpr ⟨i,by simpa using h,by simp [e]⟩
    have := List.mem_zipIdx (perm.mem_iff.mp (List.mem_flatMap.mpr ⟨p,hp,inside⟩))
    have mem : a ∈ s.space.loc .read la.toNat 16 := this.2.2 ▸ List.getElem_mem ..
    exact ⟨permits_loc a mem,held.allows (size.symm ▸ mem)⟩
  have value := eq 0#128
  rw [gatherPerm _ _ perm,readIndexed] at value
  simp at value
  have read := held.values
  rw [size] at read
  rw [Contents.read,read,ofBytes_toBytes (n := 16)] at value
  exact value.symm ▸ k

theorem Runs.load128 {op Q} {r : Regs} {off : U64} {seg : Seg} {v : Bits 128}
    (move : op = .move ∨ op = .alignedMove)
    (saved : Plain x.saved.user) (restarts : s.Restarts x) (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (low : la.toNat + 16 ≤ 2^47) (names : Names r seg off 16 la)
    (k : Q v r x) : s.Runs (Sem.loadAt op seg off 128) r x Q := by
  refine .bind (.done (o.linearAligned names ⟨low,by decide⟩) ?_)
  exact .bind (.done rfl (.bind (.done (o.programAccess _) (.lift (.load128 move saved restarts held low k)))))


def Outside (loc : Loc) (before after : Contents) : Prop :=
  ∀ a, a ∉ loc → after.get a = before.get a

theorem Outside.write {loc : Loc} {before after : Contents} {bytes : Bytes}
    (same : Outside loc before after) (inside : ∀ a ∈ bytes.loc, a ∈ loc) :
    Outside loc before (after.write bytes) := by
  intro a out
  rw [Contents.get_write,written_outside (fun h => out (inside a h)),same a out]

theorem Outside.finish {loc : Loc} {before after : Contents} (same : Outside loc before after)
    {bytes : Bytes} (all : bytes.loc = loc) : after.write bytes = before.write bytes := by
  apply Table.ext
  intro a
  rw [Contents.get_write,Contents.get_write]
  by_cases h : a ∈ bytes.loc
  · exact written_inside h _ _
  rw [same a (by rwa [← all])]

theorem Wp.mapWrites {gs : List α} {act : α → Prog Piece} {result : α → Piece}
    {v : Bits 128} {loc : Loc} {Q}
    (ok : ∀ g ∈ gs, ∀ y : InstrState, Plain y.saved.user → s.Restarts y →
      ∀ P : Piece → InstrState → Prop, P (result g) y → s.Wp (act g) y P)
    (allowed : s.space.Permits .write loc) (w : s.footprint.Writes loc)
    (inside : ∀ a ∈ Bytes.loc ((gs.map result).flatMap (placed v)), a ∈ loc)
    (saved : Plain x.saved.user) (retry : ∀ mem, Outside loc x.mem mem → s.Restarts {x with mem})
    (k : Q () (x.write ((gs.map result).flatMap (placed v)))) :
    s.Wp (Prog.forM (fun p => do storePiece .plain v (← p)) (gs.map act)) x Q := by
  induction gs generalizing x with
  | nil => exact k
  | cons g gs ih =>
    rw [List.map_cons,List.flatMap_cons] at inside k
    simp only [Bytes.loc,List.map_append,List.forall_mem_append] at inside
    rw [List.map_cons,Prog.forM]
    refine .bind (.bind (ok g (.head _) x saved (retry _ (fun _ _ => rfl)) _
      ⟨fun a h => allowed a (inside.1 a h),fun a h => w a (inside.1 a h),?_⟩))
    refine ih (fun a h => ok a (.tail _ h)) inside.2 saved ?_ ?_
    · intro mem same
      refine retry mem fun a out => ?_
      exact (same a out).trans ((Outside.write (before := x.mem) (after := x.mem)
        (bytes := placed v (result g)) (fun _ _ => rfl) inside.1) a out)
    simpa only [placed,InstrState.write,Contents.write,List.foldl_append] using k

theorem Wp.store128 {cpu op Q} {v : Bits 128}
    (move : op = .move ∨ op = .alignedMove)
    (saved : Plain x.saved.user) (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat bytes)
    (size : bytes.length = 16) (low : la.toNat + 16 ≤ 2^47)
    (retry : ∀ mem, Outside (s.space.loc .write la.toNat 16) x.mem mem → s.Restarts {x with mem})
    (k : Q () (x.write ((s.space.loc .write la.toNat 16).place v))) :
    s.Wp (storeLinear cpu op .plain ⟨.write,.user,.b64⟩ la v) x Q := by
  let loc := s.space.loc .write la.toNat 16
  have w : s.footprint.Writes loc := by unfold loc; rw [← size]; exact held.writes
  have unique : (loc.place v).loc.Nodup := by rw [Loc.place_loc]; exact uniqueLoc apart
  refine .bind (.widePieces move saved (retry _ (fun _ _ => rfl)) held size low fun α gs act result ok perm => ?_)
  let stores : Bytes := (gs.map result).flatMap (placed v)
  have places : stores.Perm (loc.place v) := by
    unfold stores
    simp only [funext (placeIndexed v),← List.map_flatMap]
    exact perm.map (fun y => (y.1,v.lane 8 y.2))
  have inside : ∀ a ∈ stores.loc, a ∈ loc := by
    intro a h
    rw [← Loc.place_loc loc v]
    exact (places.map Prod.fst).mem_iff.mp h
  have finish : Q () (x.write stores) := by
    simpa only [InstrState.write,writePerm places unique] using k
  have once := Wp.mapWrites ok permits_loc w inside saved retry (Q := Q) finish
  have twice : s.Wp (Prog.forM (fun p => do storePiece .plain v (← p))
      (gs.map act ++ gs.map act)) x Q := by
    rw [← List.map_append]
    refine Wp.mapWrites (result := result) (v := v) ?_ permits_loc w ?_ saved retry ?_
    · simp only [List.forall_mem_append]; exact ⟨ok,ok⟩
    · simp only [List.map_append,List.flatMap_append,Bytes.loc,List.forall_mem_append]
      exact ⟨inside,inside⟩
    rw [List.map_append,List.flatMap_append]
    have out := Outside.write (before := x.mem) (after := x.mem) (fun _ _ => rfl) (bytes := stores) inside
    have overwrite : (x.mem.write stores).write stores = x.mem.write stores := by
      rw [writePerm places unique, out.finish (Loc.place_loc loc v)]
      exact (writePerm places unique _).symm
    simpa only [InstrState.write,Contents.write,List.foldl_append,stores] using
      (show Q () {x with mem := (x.mem.write stores).write stores} from overwrite.symm ▸ finish)
  refine .bind (.bind ?_)
  unfold showsIf
  split
  · refine .choice fun b => ?_
    cases b
    · exact once
    exact twice
  exact once

theorem Runs.store128 {op Q} {r : Regs} {off : U64} {seg : Seg} {v : Bits 128}
    (move : op = .move ∨ op = .alignedMove)
    (saved : Plain x.saved.user) (o : Ordinary s.config r) (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .write la.toNat bytes)
    (size : bytes.length = 16) (low : la.toNat + 16 ≤ 2^47) (names : Names r seg off 16 la)
    (retry : ∀ mem, Outside (s.space.loc .write la.toNat 16) x.mem mem → s.Restarts {x with mem})
    (k : Q () r (x.write ((s.space.loc .write la.toNat 16).place v))) :
    s.Runs (Sem.storeAt op .plain seg off v) r x Q := by
  refine .bind (.done (o.linearAligned names ⟨low,by decide⟩) ?_)
  exact .bind (.done rfl (.bind (.done (o.programAccess _) (.lift (.store128 move saved apart held size low retry k)))))

end X86.User.WpEnv
