module
public import X86Proof.Proofs.Holds
public import X86Proof.Proofs.Insn

@[expose] public section
namespace X86.User.WpEnv
open Prog Physical
variable {s : WpEnv} {x : InstrState} {α : Type}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem Wp.choice {d Q} (k : ∀ b, Q b x) : s.Wp (shows d) x Q :=
  ⟨trivial,fun b _ => k b⟩

theorem Wp.reorder {ps : List α} {passes Q} (k : ∀ ys, ys.Perm ps → Q ys x) :
    s.Wp (Prog.reorder passes ps) x Q := by
  induction ps generalizing Q with
  | nil => exact k [] .nil
  | cons a ps ih =>
    rw [Prog.reorder]
    refine .bind (ih fun ys perm => .bind ?_)
    have h (i : Nat) : (ys.take i ++ a :: ys.drop i).Perm (a :: ps) :=
      List.perm_middle.trans (.cons a (by simpa using perm : (ys.take i ++ ys.drop i).Perm ps))
    unfold anyUpTo
    split
    · exact k _ (h 0)
    · exact ⟨trivial,fun i _ => k _ (h i)⟩

def indexed (p : Piece) := p.loc.zipIdx p.offset

theorem grouped (starts : Nat → Bool) (offset : Nat) (loc : Loc) :
    ((groups starts offset loc).map (fun g => Piece.mk g.1 g.2)).flatMap indexed =
      loc.zipIdx offset := by
  induction loc generalizing offset with
  | nil => rfl
  | cons a loc ih =>
    have h := ih (offset + 1)
    rw [groups, List.zipIdx_cons, ← h]
    cases e : groups starts (offset + 1) loc with
    | nil => rfl
    | cons next rest =>
      simp only [Physical.join]
      split
      · rfl
      · have first : next.1 = offset + 1 := by
          cases loc with
          | nil => contradiction
          | cons b more =>
            rw [groups] at e
            simp only [Physical.join] at e
            split at e
            · cases e; rfl
            · split at e <;> cases e <;> rfl
        simp [indexed,List.zipIdx_cons,first]

theorem Wp.splitPieces {cpu store loc Q}
    (k : ∀ ps, (ps.flatMap indexed).Perm (loc.zipIdx 0) → Q ps x) :
    s.Wp (Physical.split cpu .ordinary store ⟨0,loc⟩) x Q := by
  have same : Q [⟨0,loc⟩] x := k _ (by simp [indexed])
  unfold Physical.split
  refine .bind ?_
  have tear : ∀ b : Bool, s.Wp (if b then do
      arrange .ordinary store (cut (← grain .ordinary store (lineOffset (loc.headD 0)) loc.length) ⟨0,loc⟩)
    else pure [⟨0,loc⟩]) x Q := by
    intro b
    cases b
    · exact same
    have arr (f : Nat → Bool) : s.Wp (arrange .ordinary store (cut f ⟨0,loc⟩)) x Q := by
      let ps := cut f ⟨0,loc⟩
      have perm {ys} (p : List.Perm ys ps) : Q ys x :=
        k _ (by rw [← grouped (fun i => f (i - 0)) 0 loc]; exact p.flatMap_right indexed)
      change s.Wp (shuffle _ ps) x Q
      unfold shuffle
      refine .bind ?_
      unfold reorders
      split
      · exact perm .rfl
      · refine .choice fun c => ?_
        cases c
        · exact perm .rfl
        · exact .reorder fun _ p => perm p
    refine .bind (.bind (.choice fun c => ?_))
    cases c
    · refine .bind ?_
      unfold showsIf
      split
      · exact .choice fun _ => arr _
      · exact arr _
    · exact .bind (.bind (.choice fun _ => arr _))
  unfold tears
  split
  · exact tear false
  · exact .choice tear

def pick (m : Contents) (n : Nat) (b : PAddr × Nat) : Bits n :=
  BitVec.ofNat n (m.get b.1).toNat <<< (8 * b.2)

def gathered (m : Contents) (n : Nat) (l : List (PAddr × Nat)) :=
  l.foldr (fun b z => pick m n b ||| z) 0#n

theorem readIndexed (m : Contents) (n : Nat) (l : Loc) (k : Nat) :
    gathered m n (l.zipIdx k) = m.read n l <<< (8 * k) := by
  induction l generalizing k with
  | nil => simp [gathered,Contents.read,Bits.ofBytes,Bits.ofList,Bits.ofNat]
  | cons a l ih =>
    rw [List.zipIdx_cons]
    change pick m n (a,k) ||| gathered m n (l.zipIdx (k+1)) = _
    rw [ih, show 8*(k+1) = 8 + 8*k by omega, BitVec.shiftLeft_add]
    unfold pick
    rw [← BitVec.shiftLeft_or_distrib]
    congr 1
    simp only [Contents.read,Bits.ofBytes,Bits.ofList,Bits.ofNat,List.map_cons,List.foldr_cons]
    rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt (m.get a).isLt, BitVec.ofNat_or,
      BitVec.or_comm,BitVec.ofNat_mul,BitVec.shiftLeft_eq_mul_twoPow,BitVec.mul_comm]
    rw [show BitVec.twoPow n 8 = BitVec.ofNat n (2^8) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]]

theorem readWide (m : Contents) (n : Nat) (l : Loc) :
    Bits.zext n (m.read (8 * l.length) l) = m.read n l := by
  have lt := value_lt (l.map m.get)
  rw [List.length_map] at lt
  apply BitVec.eq_of_toNat_eq
  simp only [Bits.zext,Contents.read,Bits.ofBytes,Bits.ofList,Bits.ofNat,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

theorem gatherPerm {xs ys : List (PAddr × Nat)} (m : Contents) (n : Nat) (p : xs.Perm ys) :
    gathered m n xs = gathered m n ys := by
  apply p.foldr_eq'
  intro a _ b _ z
  rw [← BitVec.or_assoc,BitVec.or_comm (pick m n b),BitVec.or_assoc]

theorem gatherAppend (m : Contents) (n : Nat) (xs ys : List (PAddr × Nat)) :
    gathered m n (xs ++ ys) = gathered m n xs ||| gathered m n ys := by
  induction xs with
  | nil => simp [gathered]
  | cons a xs ih =>
    change pick m n a ||| gathered m n (xs ++ ys) = pick m n a ||| gathered m n xs ||| _
    rw [ih,BitVec.or_assoc]

theorem Wp.readMany {n : Nat} {ps : List Piece} {Q}
    (allowed : ∀ p ∈ ps, ∀ a ∈ p.loc, (∃ u, s.space.lookup .read u = some a) ∧ s.footprint.stable a)
    (k : ∀ vs : List (Bits n), (∀ z, vs.foldl (· ||| ·) z =
      z ||| gathered x.mem n (ps.flatMap indexed)) → Q vs x) :
    s.Wp (Prog.mapM (loadPiece n) ps) x Q := by
  induction ps generalizing Q with
  | nil => exact k [] (by simp [gathered])
  | cons p ps ih =>
    rw [Prog.mapM]
    refine .bind (.bind ⟨trivial,.inl ⟨fun a mem => (allowed p (by simp) a mem).1,?_⟩⟩)
    intro seen same
    refine .bind (ih (fun q h => allowed q (by simp [h])) fun vs h => k (_ :: vs) ?_)
    intro z
    rw [List.foldl_cons,h,List.flatMap_cons,gatherAppend,← BitVec.or_assoc]
    have eq : p.loc.map seen.get = p.loc.map x.mem.get :=
      List.map_congr_left fun a mem => same a (allowed p (by simp) a mem).2
    rw [indexed,readIndexed,readWide]
    simp only [Contents.read,eq]

theorem Wp.readParts {ps n loc Q} (perm : (List.flatMap indexed ps).Perm (loc.zipIdx 0)) (allowed : s.space.Permits .read loc)
    (stable : ∀ a ∈ loc, s.footprint.stable a) (k : Q (x.mem.read n loc) x) :
    s.Wp (loadPieces n ps) x Q := by
  have mem (p : Piece) (hp : p ∈ ps) (a : PAddr) (ha : a ∈ p.loc) : a ∈ loc := by
    obtain ⟨i,h,e⟩ := List.getElem_of_mem ha
    have inside : (a,p.offset+i) ∈ p.loc.zipIdx p.offset := by
      exact List.mem_iff_getElem.mpr ⟨i,by simpa using h,by simp [e]⟩
    have := List.mem_zipIdx (perm.mem_iff.mp (List.mem_flatMap.mpr ⟨p,hp,inside⟩))
    exact this.2.2 ▸ List.getElem_mem ..
  unfold loadPieces
  refine .bind (.readMany (fun p hp a ha => ⟨allowed a (mem p hp a ha),stable a (mem p hp a ha)⟩)
    fun vs eq => ?_)
  have value := eq 0#n
  rw [gatherPerm _ _ perm,readIndexed] at value
  simp at value
  exact value.symm ▸ k

theorem Wp.readAll {cpu n loc Q} (allowed : s.space.Permits .read loc)
    (stable : ∀ a ∈ loc, s.footprint.stable a) (k : Q (x.mem.read n loc) x) :
    s.Wp (Physical.load cpu .ordinary n loc) x Q := by
  unfold Physical.load
  refine .bind (.splitPieces fun ps perm => ?_)
  exact .readParts perm allowed stable k

theorem writePerm {bs cs : Bytes} (p : bs.Perm cs) (unique : cs.loc.Nodup) (m : Contents) :
    m.write bs = m.write cs := by
  have maps : bs.loc.Perm cs.loc := p.map Prod.fst
  apply Table.ext
  intro a
  by_cases h : a ∈ cs.loc
  · obtain ⟨b,mem,rfl⟩ := List.mem_map.mp h
    rw [Contents.holds_iff.mp (m.holds_write (maps.symm.nodup unique)) b (p.mem_iff.mpr mem)]
    exact (Contents.holds_iff.mp (m.holds_write unique) b mem).symm
  · rw [Contents.get_write, Contents.get_write, written_outside h,
      written_outside (fun e => h (maps.mem_iff.mp e))]

def placed {n} (v : Bits n) (p : Piece) : Bytes := p.loc.place (v >>> (8*p.offset))

theorem placeIndexed {n} (v : Bits n) (p : Piece) :
    placed v p = (indexed p).map (fun y => (y.1,v.lane 8 y.2)) := by
  apply List.ext_getElem
  · simp [placed,indexed,Loc.place]
  · intro i h g
    simp [placed,indexed,Loc.place,Bits.lane,Bits.slice,BitVec.shiftRight_add, Nat.mul_add]

theorem Wp.writeMany {n} {v : Bits n} {ps : List Piece} {Q}
    (allowed : s.space.Permits .write (Bytes.loc (ps.flatMap (placed v))))
    (w : s.footprint.Writes (Bytes.loc (ps.flatMap (placed v))))
    (k : Q () (x.write (ps.flatMap (placed v)))) :
    s.Wp (Prog.forM (storePiece .plain v) ps) x Q := by
  induction ps generalizing x with
  | nil => exact k
  | cons p ps ih =>
    rw [List.flatMap_cons] at w k allowed
    simp only [AddressSpace.Permits,Footprint.Writes,Bytes.loc,List.map_append,List.forall_mem_append] at w allowed
    rw [Prog.forM]
    refine .bind ⟨allowed.1,w.1,ih allowed.2 w.2 ?_⟩
    simpa only [placed,InstrState.write,Contents.write,List.foldl_append] using k

theorem Wp.writeParts {n loc Q ps} {v : Bits n} (perm : (List.flatMap indexed ps).Perm (loc.zipIdx 0)) (unique : loc.Nodup)
    (permit : s.space.Permits .write loc) (w : s.footprint.Writes loc) (k : Q () (x.write (loc.place v))) :
    s.Wp (Prog.forM (storePiece .plain v) ps) x Q := by
  have places : (ps.flatMap (placed v)).Perm (loc.place v) := by
    simp only [funext (placeIndexed v),← List.map_flatMap]
    exact perm.map (fun y => (y.1,v.lane 8 y.2))
  have maps : (Bytes.loc (ps.flatMap (placed v))).Perm loc := by
    rw [← Loc.place_loc loc v]
    exact places.map Prod.fst
  refine .writeMany (fun a ha => permit a (maps.mem_iff.mp ha)) (fun a ha => w a (maps.mem_iff.mp ha)) ?_
  simpa only [InstrState.write,writePerm places (by rwa [Loc.place_loc])] using k

theorem Wp.writeAll {cpu n loc Q} {v : Bits n} (small : n ≤ 64) (unique : loc.Nodup)
    (permit : s.space.Permits .write loc) (w : s.footprint.Writes loc) (k : Q () (x.write (loc.place v))) :
    s.Wp (Physical.store cpu .ordinary .plain loc v) x Q := by
  unfold Physical.store
  refine .bind (.splitPieces fun ps perm => ?_)
  have one : mayRepeat n ps = .ret ps := by
    simp [mayRepeat,showsIf,Nat.not_lt.mpr small]
    rfl
  rw [storePieces,one]
  exact .writeParts perm unique permit w k

end X86.User.WpEnv
