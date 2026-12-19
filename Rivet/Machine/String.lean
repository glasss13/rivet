module
public import Rivet.Machine.Slots

@[expose] public section
namespace X86.User.WpEnv
open Prog Physical Insn
variable {s : WpEnv} {x : InstrState} {r : Regs}

theorem Runs.batchOne {α : Type} {element : Nat → Sem α} {Q : List α → Regs → InstrState → Prop}
    (one : s.Runs (element 0) r x (fun a _ y => Q [a] r y)) :
    s.Runs (StringInstr.batch ⟨0,.inOrder,false⟩ element) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.lift (.bind (.bind ?_))))))))
  exact one

theorem inOrder (ps : List MovePart) :
    Prog.reorder (passes .inOrder) ps = .ret ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [Prog.reorder,ih]
    have h : ps.takeWhile (passes .inOrder · p) = [] := by
      cases ps with
      | nil => rfl
      | cons a as =>
        have h : passes .inOrder a p = false := by
          unfold passes
          cases a.isStore <;> simp <;> rfl
        simp [h]
    change Prog.bind (Prog.anyUpTo (ps.takeWhile (passes .inOrder · p)).length) _ = _
    rw [h]
    rfl

theorem performStores {n} (v : Bits n) (ps : List Piece) :
    Physical.perform .plain [v] (ps.map fun p => ⟨0,true,p⟩) = Prog.forM (storePiece .plain v) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,perform,Prog.forM,ih]
    rfl

theorem Wp.transferValue {cpu n loc Q} {v : Bits n} (unique : loc.Nodup)
    (permit : s.space.Permits .write loc) (w : s.footprint.Writes loc) (k : Q () (x.write (loc.place v))) :
    s.Wp (Physical.transfer cpu .ordinary .plain .inOrder [⟨.value v,loc⟩]) x Q := by
  refine .bind (.bind (.bind (.bind (.bind ?_))))
  refine Wp.splitPieces fun ps perm => ?_
  change s.Wp (Prog.reorder (passes .inOrder) ((ps.map fun p => ⟨0,true,p⟩) ++ [])) x (fun a y => s.Wp (perform .plain [v] a) y Q)
  rw [List.append_nil,inOrder]
  change s.Wp (perform .plain [v] (ps.map fun p => ⟨0,true,p⟩)) x Q
  rw [performStores]
  exact .writeParts perm unique permit w k

theorem seqBind {α β γ} (t : Prog α) (g : α → Prog β) (f : β → Prog γ) :
    (t.bind g).bind f = t.bind (fun a => (g a).bind f) := by
  induction t with
  | ret | exit => rfl
  | ask q k ih => simp only [Prog.bind,ih]

theorem performLoads {n} (ps : List Piece) (rest : List MovePart) (v : Bits n) :
    perform .plain [v] (ps.map (fun p => ⟨0,false,p⟩) ++ rest) =
      (Prog.mapM (loadPiece n) ps).bind (fun vs => perform .plain [vs.foldl (· ||| ·) v] rest) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.cons_append,perform,Prog.mapM]
    simp only [Bind.bind,seqBind,List.getD,List.getElem?_cons_zero,Option.getD,List.set_cons_zero,ih]
    rfl

theorem Wp.transferMemory {cpu n src loc Q}
    (allowed : s.space.Permits .read src) (stable : ∀ a ∈ src, s.footprint.stable a)
    (unique : loc.Nodup) (permit : s.space.Permits .write loc) (w : s.footprint.Writes loc)
    (k : Q () (x.write (loc.place (x.mem.read n src)))) :
    s.Wp (Physical.transfer cpu .ordinary .plain .inOrder [⟨.memory src,loc⟩] (n := n)) x Q := by
  refine .bind (.bind (.bind (.bind (.splitPieces fun ps rp => .bind (.splitPieces fun qs wp => ?_)))))
  let stores : List MovePart := qs.map fun p => ⟨0,true,p⟩
  let loads : List MovePart := ps.map fun p => ⟨0,false,p⟩
  change s.Wp (Prog.reorder (passes .inOrder) ((loads ++ stores) ++ [])) x
    fun a y => s.Wp (perform .plain [0#n] a) y Q
  rw [List.append_nil,inOrder]
  change s.Wp (perform .plain [0#n] (loads ++ stores)) x Q
  rw [performLoads]
  suffices h : s.Wp ((loadPieces n ps).bind fun v => perform .plain [v] stores) x Q by
    unfold loadPieces at h
    rw [show Bind.bind = @Prog.bind (List (Bits n)) (Bits n) from rfl,seqBind] at h
    exact h
  refine .bind (.readParts rp allowed stable ?_)
  rw [performStores]
  exact .writeParts wp unique permit w k

theorem Probe.bindSem {α β} {m : Sem α} {f : α → Sem β} {a b r'}
    (p : s.Probe x (a,r') (m s.env r) false) (k : s.Probe x b (f a s.env r') false) :
    s.Probe x b ((m >>= f) s.env r) false := p.bind k

theorem Probe.locate {la : U64} {kind n bytes seg} (bound : 0 < n ∧ n ≤ 8) (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (low : la.toNat + n ≤ 2 ^ 47)
    (flat : Segmentation.longModeBase r seg = 0#64) :
    s.Probe x (s.space.loc kind la.toNat n,r) (Sem.locate seg la n kind s.env r) false := by
  have span : Span la n := ⟨low,bound.1⟩
  refine .bindSem (a := la) (r' := r) ?_ (.bindSem (a := ⟨kind,.user,.b64⟩) (r' := r) ?_ ?_)
  · rw [o.linearAligned (Names.flat flat span) span]; exact ⟨rfl,rfl⟩
  · rw [o.programAccess _]; exact ⟨rfl,rfl⟩
  · exact (Probe.locateWord ⟨bound.1,by omega⟩ plain restarts held size low).bind ⟨rfl,rfl⟩

theorem Probe.rethrow {α β} {v : α} {a : β} {t : Prog α} {d}
    {g : Sum Exception α → Prog β}
    (p : s.Probe x v t d) (ok : g (.inr v) = .ret a)
    (raises : ∀ err, g (.inl err) = .exit (.raise err)) :
    s.Probe x a (t.attempt.bind g) d := by
  induction t generalizing d with
  | ret =>
    obtain ⟨rfl,rfl⟩ := p
    rw [Prog.attempt,Prog.bind,ok]; exact ⟨rfl,rfl⟩
  | exit err =>
    cases err <;> try exact p
    rw [Prog.attempt,Prog.bind,raises]; exact p
  | ask q k ih =>
    refine ⟨p.1,fun old => (p.2 old).mono fun i y h => ?_⟩
    obtain ⟨f,rfl,h⟩ := h
    exact ⟨f,rfl,ih i h⟩

theorem Probe.copySource {w seg loc}
    (p : s.Probe x (loc,r) (StringInstr.source ⟨.movs seg .once,w,.b64⟩ seg 0 s.env r) false) :
    s.Probe x (loc,r) (StringInstr.copySource ⟨.movs seg .once,w,.b64⟩ seg 0 s.env r) false := by
  unfold StringInstr.copySource Sem.attempt Sem.detach Sem.lift
  simp only [Bind.bind,Prog.bind,seqBind]
  refine .rethrow (v := loc) (Probe.bind p ⟨rfl,rfl⟩) rfl ?_
  intro e
  cases e <;> rfl

theorem Runs.locateBoth {a b : Loc} {m n : Sem Loc} {Q}
    (left : s.Probe x (a,r) (m s.env r) false) (right : s.Probe x (b,r) (n s.env r) false)
    (k : Q (a,b) r x) : s.Runs (Insn.locateBoth m n) r x Q := by
  refine .bind (.done rfl (.bind (.done rfl (.lift ?_))))
  have l : s.Probe x a ((m s.env r).bind fun v => .ret v.1) false := left.bind ⟨rfl,rfl⟩
  have h : s.Probe x b ((n s.env r).bind fun v => .ret v.1) false := right.bind ⟨rfl,rfl⟩
  have p := (l.par (ch := .laterFaultFirst) h).wp (Q := fun z => Q z r) k
  rw [Bool.or_false] at p
  exact p

end X86.User.WpEnv
