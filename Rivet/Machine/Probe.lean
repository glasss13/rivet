module
public import Rivet.Machine.Pieces
public import X86Proof.Proofs.Linear

@[expose] public section
namespace X86.User.WpEnv
open Prog Physical
variable {s : WpEnv} {x : InstrState} {α : Type} {kind : AccessKind}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {β γ : Type} {a : α} {b : β} {d e : Bool} {t : Prog α} {u : Prog β}

def Probe (s : WpEnv) (x : InstrState) (a : α) : Prog α → Bool → Prop
  | .ret v, d => d = false ∧ v = a
  | .exit (.raise err), d => d = true ∧ s.onFault err { x with delayed := true }
  | .exit _, _ => False
  | .ask q k, d => Req.Modelled s.space x.saved q ∧
      ∀ old, ReqWp s.config s.space s.footprint {x with delayed := old} q fun v y =>
        ∃ f, y = {x with delayed := old || f} ∧ Probe s x a (k v) (d || f)

theorem Probe.wp {Q} (h : s.Probe x a t d) (ok : Q a x) :
    s.Wp t {x with delayed := x.delayed || d} Q := by
  induction t generalizing d with
  | ret => obtain ⟨rfl,rfl⟩ := h; rw [Bool.or_false]; exact ok
  | exit err =>
    cases err <;> try exact h
    obtain ⟨rfl,h⟩ := h
    rw [Bool.or_true]; exact h
  | ask q k ih =>
    refine ⟨h.1,(h.2 _).mono fun v y p => ?_⟩
    obtain ⟨f,rfl,p⟩ := p
    rw [Bool.or_assoc]
    exact ih v p

theorem Probe.bind {g : α → Prog β} (h : s.Probe x a t d) (next : s.Probe x b (g a) false) :
    s.Probe x b (t.bind g) d := by
  induction t generalizing d with
  | ret => obtain ⟨rfl,rfl⟩ := h; exact next
  | exit err => cases err <;> exact h
  | ask q k ih =>
    refine ⟨h.1,fun old => (h.2 old).mono fun v y p => ?_⟩
    obtain ⟨f,rfl,p⟩ := p
    exact ⟨f,rfl,ih v p⟩

theorem Probe.choose {g : Bool → Prog α} (h : ∀ i, s.Probe x a (g i) d) :
    s.Probe x a (Prog.anyBool.bind g) d :=
  ⟨trivial,fun _ i _ => ⟨false,by simp,by rw [Bool.or_false]; exact h (i != 0)⟩⟩

theorem Probe.shows {g : Bool → Prog α} {ch} (h : ∀ i, s.Probe x a (g i) d) :
    s.Probe x a ((Prog.shows ch).bind g) d :=
  ⟨trivial,fun _ i _ => ⟨false,by simp,by rw [Bool.or_false]; exact h i⟩⟩

theorem Probe.overtake {c : γ} {resume : Prog β → Prog γ} (h : s.Probe x b u e)
    (next : ∀ v f, s.Probe x b v f → s.Probe x c (resume v) (d || f)) :
    s.Probe x c (Prog.overtake resume u) (d || e) := by
  induction u generalizing e with
  | ret => exact next _ _ h
  | exit err =>
    rw [Prog.overtake]
    refine .choose fun i => ?_
    cases i
    · exact next _ _ h
    · cases err <;> try exact h
      obtain ⟨rfl,h⟩ := h
      exact ⟨by simp,h⟩
  | ask q k ih =>
    rw [Prog.overtake]
    refine .choose fun i => ?_
    cases i
    · exact next _ _ h
    · refine ⟨h.1,fun old => (h.2 old).mono fun v y p => ?_⟩
      obtain ⟨f,rfl,p⟩ := p
      exact ⟨f,rfl,by rw [Bool.or_assoc]; exact ih v p⟩

theorem Probe.interleave (h : s.Probe x a t d) (g : s.Probe x b u e) :
    s.Probe x (a,b) (Prog.interleave t u) (d || e) := by
  induction t generalizing d e u with
  | ret =>
    obtain ⟨rfl,rfl⟩ := h
    rw [Prog.interleave,Bool.false_or]
    exact g.bind ⟨rfl,rfl⟩
  | exit err =>
    rw [Prog.interleave]
    refine g.overtake fun v f _ => ?_
    cases err <;> try exact h
    obtain ⟨rfl,h⟩ := h
    exact ⟨by simp,h⟩
  | ask q k ih =>
    rw [Prog.interleave]
    refine g.overtake fun v f hv => ⟨h.1,fun old => (h.2 old).mono fun i y p => ?_⟩
    obtain ⟨j,rfl,p⟩ := p
    exact ⟨j,rfl,by rw [Bool.or_right_comm]; exact ih i p hv⟩

theorem Probe.par {ch} (h : s.Probe x a t false) (g : s.Probe x b u false) :
    s.Probe x (a,b) (Prog.par ch t u) false := by
  refine .shows fun c => ?_
  cases c
  · exact h.bind (g.bind ⟨rfl,rfl⟩)
  · exact h.interleave g

theorem Probe.page {la : U64} {base n}
    (saved : Plain x.saved.user) (restarts : s.Restarts x)
    (low : la.toNat < 2 ^ 47) (found : s.space.lookup kind la.toNat = some base) :
    s.Probe x (List.range' base n) (locateInPage la n ⟨kind,.user,.b64⟩) false := by
  have shadow : Access.isShadow ⟨kind, .user, .b64⟩ = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  unfold locateInPage Physical.translate
  rw [wrap64]
  refine ⟨?_,fun old => ⟨?_,fun c => ?_,fun _ beyond => nomatch found.symm.trans beyond.refused⟩⟩
  · simp [Req.Modelled,shadow,saved.keys,canonical_low low,Access.isUser]
  · rw [AddressSpace.translate,found]
    exact ⟨false,by simp,rfl,rfl⟩
  · exact ⟨true,by simp,rfl,restarts _ _ c (by rw [found]; rfl)⟩

theorem Probe.pages {ch} {u : Prog α} (h : s.Probe x a t false) {b : α} (g : s.Probe x b u false) :
    s.Probe x [a,b] (Prog.parAll ch [t,u]) false := by
  refine .shows fun c => ?_
  cases c
  · refine h.bind ?_
    have tail : s.Probe x [b] (Prog.mapM (fun t => t) [u]) false := g.bind ⟨rfl,rfl⟩
    exact tail.bind ⟨rfl,rfl⟩
  · have last : s.Probe x ([] : List α) (Prog.interleaveAll []) false := ⟨rfl,rfl⟩
    have tail : s.Probe x [b] (Prog.interleaveAll [u]) false :=
      (g.interleave last).bind ⟨rfl,rfl⟩
    exact (h.interleave tail).bind ⟨rfl,rfl⟩

end X86.User.WpEnv
