module
public import Rivet.Machine.Flat
public import X86.Encode.Portable
import X86.Proofs.Encode.RoundTrip
@[expose] public section
namespace Rivet
open X86 X86.User X86.User.Linux X86.User.WpEnv
namespace Internal

def Running (X : Context) (s : MachineState) (c : Changes) (Q : MachineState → Prop) : Continue :=
  fun b w => Valid X b w ∧
    (observe X.initial b w).SameExcept s c ∧ Q (observe X.initial b w)

theorem Running.of {X s c b w t} {Q : MachineState → Prop} (m : Snapshot X t b w)
    (kept : t.SameExcept s c) (post : Q t) : Running X s c Q b w :=
  ⟨m.valid, m.eq ▸ kept, m.eq ▸ post⟩

def Exited (X : Context) (s : MachineState) (c : Changes) (Q : MachineState → Prop) : Exit :=
  fun trace status => ∃ t code, status = .exited code ∧ t.status = .exited code ∧
    t.files = trace.foldl updateFiles X.initial ∧ t.SameExcept s c ∧ Q t

structure Reaches (start : MachineState) (changes : Changes) (post : MachineState → Prop)
    (current : MachineState := start) : Prop where
  live : ∀ {X a v}, Snapshot X current a v →
    Run X (Running X start changes post) (Exited X start changes post) a v
  stopped : ∀ code, current.status = .exited code → current.SameExcept start changes ∧ post current

end Internal
open Internal

theorem Block.done {s t : MachineState} {c : Changes} {Q : MachineState → Prop}
    (post : Q t := by rivet_known) (kept : t.SameExcept s c := by rivet_known) : Reaches s c Q t :=
  ⟨fun m => .done (.of m kept post),fun _ _ => ⟨kept,post⟩⟩

theorem Block.then {t₀ s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (inner : Reaches t₀ c₁ P t)
    (rest : ∀ next, next.SameExcept t₀ c₁ → P next → Reaches s c Q next := by
      intro next kept post
      exact Block.done post) : Reaches s c Q t := by
  constructor
  · intro X a v m
    refine (inner.live m).bind ?_ ?_
    · rintro b w ⟨ok,kept,h⟩
      exact (rest _ kept h).live ⟨ok,rfl⟩
    · rintro trace status ⟨next,code,rfl,stop,files,kept,h⟩
      exact ⟨next,code,rfl,stop,files,(rest next kept h).stopped code stop⟩
  intro code stop
  obtain ⟨kept,h⟩ := inner.stopped code stop
  exact (rest t kept h).stopped code stop

-- A step describes the whole successor, so the walk needs only code equality from its frame.
theorem Internal.Block.thenStep {s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (step : Internal.Reaches t c₁ P) (rest : ∀ next, next.code = t.code → P next → Internal.Reaches s c Q next) :
    Internal.Reaches s c Q t :=
  Block.then step fun next kept => rest next kept.sameCode

theorem Block.loop {t : MachineState} {c : Changes} {exit : MachineState → Prop}
    (invariant : MachineState → Prop) (measure : MachineState → Nat) (initial : invariant t)
    (body : ∀ current, current.SameExcept t c → invariant current →
      Internal.Reaches t c (fun next => invariant next ∧ measure next < measure current ∨ exit next) current) :
    Internal.Reaches t c exit := by
  suffices loop : ∀ bound current, measure current = bound → current.SameExcept t c → invariant current →
      Internal.Reaches t c exit current from
    loop (measure t) t rfl Internal.MachineState.SameExcept.refl initial
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    intro current eq same inv
    exact Block.then (body current same inv) fun next kept outcome =>
      match outcome with
      | .inl ⟨again, smaller⟩ => ih (measure next) (eq ▸ smaller) next rfl kept again
      | .inr out => Block.done out kept

/-- A contract independent of a particular implementation. The initial state and its
precondition determine which registers and regions may differ on exit. -/
structure Effect where
  requires : MachineState → Prop := fun _ => True
  changes : ∀ s, «requires» s → Changes
  ensures : MachineState → MachineState → Prop

/-- A starting point for a block. Larger predicates such as Starts also work. -/
abbrev Code.at (code : Code) (pc : BitVec 64) (s : MachineState) : Prop :=
  s.Holds code ∧ s.status = .running pc

abbrev Effect.endingAt (e : Effect) (pc : BitVec 64) : Effect :=
  { e with ensures := fun s t => t.status = .running pc ∧ e.ensures s t }

/-- Every execution from an admissible entry state reaches the postcondition in finitely many steps. -/
def Block (entry : MachineState → Prop) (e : Effect) : Prop :=
  ∀ s, (entry : entry s) → (pre : e.requires s) →
    Internal.Reaches s (e.changes s pre) (e.ensures s)


namespace Internal

def observed (code : Rivet.Code) (address : BitVec 64) (len : Nat) :=
  (List.range len).map fun i => code (address + BitVec.ofNat 64 i)

def expected (bs : List Byte) := bs.map fun b => some b.toFin

def Has (s : MachineState) (p : BitVec 64) (bs : List Byte) : Prop :=
  ∀ i b, bs[i]? = some b → s.code (p + BitVec.ofNat 64 i) = some b.toFin

theorem Has.ofCode (s : MachineState) (code : Rivet.Code) (p : BitVec 64) (bs : List Byte)
    (holds : s.Holds code) (eq : observed code p bs.length = expected bs) : Has s p bs := by
  intro i b at_i
  have found := congrArg (·[i]?) eq
  have bound := (List.getElem?_eq_some_iff.mp at_i).choose
  simp only [observed, expected, List.getElem?_map, List.getElem?_range bound, at_i,
    Option.map_some, Option.some.injEq] at found
  exact holds _ _ found

abbrev Portable (bs : List Byte) (i : Instr) : Prop :=
  bs ∈ portableEncodings (Encode.baseline .long64 cpuFeatures) i

variable {s : MachineState} {X : Context} {a : Visible} {v : V}
  {p : BitVec 64} {bs : List Byte} {i : Instr}

theorem Snapshot.fetch (h : Snapshot X s a v) (loc : s.status = .running p) (bytes : Has s p bs)
    (decodes : Portable bs i) (low : p.toNat + bs.length ≤ 2 ^ 47) :
    Fetches (fun _ _ _ => true) X.config X.footprint a.toIntRegs v bs i (p + BitVec.ofNat 64 bs.length) := by
  have eq := ExecutionStatus.running.inj (h.pc.symm.trans loc)
  subst p
  refine ⟨⟨?_⟩, low, fun j => fun _ => portableEncodingsDecode _ _ _ _ (Encode.extends_baseline (X.features j)) decodes, rfl, fun _ _ _ => rfl⟩
  intro k b found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  have at_k := bytes k b found
  unfold MachineState.code at at_k
  split at at_k
  next ok =>
    have here := h.flat.byte .execute _ ok
    have addr : BitVec.toNat (a.rip + BitVec.ofNat 64 k) = a.rip.toNat + k := by
      unfold Bits.toNat at *
      bv_omega
    rw [addr, Option.some.inj at_k] at here
    exact here
  next => contradiction

theorem oneUpdate {c : Changes} {P : MachineState → Prop}
    (loc : s.status = .running p) (bytes : Has s p bs) (decodes : Portable bs i)
    (low : p.toNat + bs.length ≤ 2 ^ 47)
    (exec : ∀ {X a v}, Snapshot X s a v → ∀ onFault j saved,
        let env : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, ⟨X.config.cfg.cpu j, saved⟩⟩
        Ordinary X.config saved → visible saved.user = a → env.Restarts ⟨saved, v.mem, false⟩ →
        Visible.updates env i { a with rip := p + BitVec.ofNat 64 bs.length } ⟨saved, v.mem, false⟩ fun b m =>
          Running X s c P b { v with mem := m }) : Reaches s c P := by
  constructor
  · intro X a v m
    refine .step (Running X s c P) ?_ (fun _ _ h => .done h)
    intro σ plan x goal next _
    refine .compute (m.fetch loc bytes decodes low) ?_
    intro f j saved env o eq restarts _ r ord now
    exact (exec m f j saved o eq restarts r ord now).mono fun _ _ _ ⟨same,b,vec,kept,h⟩ =>
      ⟨same,b,vec,kept,next _ _ h⟩
  · intro code stop
    rw [loc] at stop
    contradiction

theorem oneOf {c : Changes} {P : MachineState → Prop}
    (loc : s.status = .running p) (bytes : Has s p bs) (decodes : Portable bs i)
    (low : p.toNat + bs.length ≤ 2 ^ 47)
    (exec : ∀ {X a v}, Snapshot X s a v → ∀ onFault j saved,
        let env : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, ⟨X.config.cfg.cpu j, saved⟩⟩
        Ordinary X.config saved → visible saved.user = a → env.Restarts ⟨saved, v.mem, false⟩ →
        Visible.computes env i { a with rip := p + BitVec.ofNat 64 bs.length } ⟨saved, v.mem, false⟩ fun b m =>
          Running X s c P { a with toIntRegs := b } { v with mem := m }) : Reaches s c P := by
  refine oneUpdate loc bytes decodes low ?_
  intro X a v m f j saved env o eq restarts r ord now
  refine (exec m f j saved o eq restarts r ord now).mono ?_
  rintro _ _ _ ⟨same,b,rfl,h⟩
  refine ⟨same,b,r.vec,rfl,?_⟩
  rw [show r.vec = a.vec from congrArg Visible.vec now]
  exact h

theorem oneVisible {c : Changes} {t : MachineState}
    (loc : s.status = .running p) (bytes : Has s p bs) (decodes : Portable bs i)
    (low : p.toNat + bs.length ≤ 2 ^ 47) (frame : t.SameExcept s c)
    (exec : ∀ {X a v}, Snapshot X s a v → ∀ onFault j saved,
        let env : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, ⟨X.config.cfg.cpu j, saved⟩⟩
        Ordinary X.config saved → visible saved.user = a → env.Restarts ⟨saved, v.mem, false⟩ →
        Visible.computes env i { a with rip := p + BitVec.ofNat 64 bs.length } ⟨saved, v.mem, false⟩ fun b m =>
          Snapshot X t { a with toIntRegs := b } { v with mem := m }) : Reaches s c (· = t) := by
  refine oneOf loc bytes decodes low ?_
  intro X a v m f j saved env o eq restarts r ord now
  exact (exec m f j saved o eq restarts r ord now).mono fun _ _ _ ⟨same,b,kept,h⟩ =>
    ⟨same,b,kept,.of h frame rfl⟩

theorem one {c : Changes} {t : MachineState}
    (loc : s.status = .running p) (bytes : Has s p bs) (decodes : Portable bs i)
    (low : p.toNat + bs.length ≤ 2 ^ 47) (frame : t.SameExcept s c)
    (exec : ∀ {X a v}, Snapshot X s a v → ∀ onFault j saved,
        let env : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, ⟨X.config.cfg.cpu j, saved⟩⟩
        Ordinary X.config saved → visible saved.user = a → env.Restarts ⟨saved, v.mem, false⟩ →
        env.Computes i { a.toIntRegs with rip := p + BitVec.ofNat 64 bs.length } ⟨saved, v.mem, false⟩ fun b m =>
          Snapshot X t { a with toIntRegs := b } { v with mem := m }) : Reaches s c (· = t) := by
  refine oneVisible loc bytes decodes low frame ?_
  intro X a v m f j saved env o eq rst r ord now
  exact exec m f j saved o eq rst r ord (congrArg Visible.toIntRegs now)

end Internal
end Rivet
