module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.Code
public import Rivet.Laws.Memory
public import Rivet.Laws.Operands
public import Rivet.Laws.Changes
import all Rivet.Interpreter.Machine
-- Block contracts: what execution reaches from a state, and what it changed on the way.
@[expose] public section
namespace Rivet

@[simp] private theorem ArbitraryChoices.drop_zero (choices : ArbitraryChoices) : choices.drop 0 = choices := by
  funext index
  simp [drop]

@[simp] private theorem ArbitraryChoices.drop_drop (choices : ArbitraryChoices) (first second : Nat) :
    (choices.drop first).drop second = choices.drop (first + second) := by
  funext index
  simp [drop, Nat.add_assoc]

private theorem execute_zero (state : MachineState) (choices : ArbitraryChoices) :
    execute 0 state choices = state := by
  rw [execute]

private theorem execute_succ (steps : Nat) (state : MachineState) (choices : ArbitraryChoices) :
    execute (steps + 1) state choices =
      execute steps (step state (choices 0)) (choices.drop 1) := by
  rw [execute]

private theorem execute_add (firstSteps secondSteps : Nat) (state : MachineState)
    {choices : ArbitraryChoices} :
    execute (firstSteps + secondSteps) state choices =
      execute secondSteps (execute firstSteps state choices) (choices.drop firstSteps) := by
  induction firstSteps generalizing state choices with
  | zero => simp [execute_zero]
  | succ firstSteps inductionHypothesis =>
    simpa [Nat.succ_add, execute_succ, Nat.add_comm] using
      inductionHypothesis (step state (choices 0)) (choices := choices.drop 1)

-- From `current`, for every choice of what a step does not determine, execution reaches in finitely many steps a
-- state that is `start` except for `changes` and satisfies `post`. A contract is stated from its start
-- (`current` is `start`); while stepping through it, `current` is the state reached so far.
structure Changes.Block (start : MachineState) (changes : Changes) (post : MachineState → Prop)
    (current : MachineState := start) : Prop where
  private mk ::
  private allChoices : ∀ choices : ArbitraryChoices, ∃ final,
    (∃ steps, execute steps current choices = final) ∧ final.Except start changes ∧ post final

export Changes (Block)

-- `t.Except s c`, the code aside: what an instruction's writes leave alone. That the code of `t` is the
-- code of `s` is the step's to say, of every instruction at once.
private abbrev MachineState.ExceptCode (t s : MachineState) (c : Changes) : Prop :=
  t.code = s.code → t.Except s c

private theorem Block.of_step {c : Changes} {post : MachineState → Prop}
    (kept : ∀ final, post final → final.ExceptCode initial c)
    (transition : ∀ choice, post (step initial choice)) :
    Block initial c post :=
  ⟨fun choices => ⟨step initial (choices 0), ⟨1, by rw [execute_succ, execute_zero]⟩,
    kept _ (transition (choices 0)) (Internal.MachineState.code_step initial _), transition (choices 0)⟩⟩

-- `done` and `then` prove a block from a state `t` it has reached, so they also apply at its start.
-- `done` proves `Q` and the change by reading `t` back to `s`, unless given proofs.

theorem Block.done {s t : MachineState} {c : Changes} {Q : MachineState → Prop}
    (holds : Q t := by rivet_known) (kept : t.Except s c := by rivet_known) : Block s c Q t :=
  ⟨fun choices => ⟨t, ⟨0, execute_zero t choices⟩, kept, holds⟩⟩

-- A nested block from `t` (whose own start is `t₀`, usually `t`), then the rest of this block from
-- every state it can end in, knowing what the nested block left alone. The nested block may change
-- anything on the way: only this block's end is compared with its start.
theorem Block.then {t₀ s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (inner : Block t₀ c₁ P t) (rest : ∀ next, next.Except t₀ c₁ → P next → Block s c Q next) :
    Block s c Q t := by
  constructor
  intro choices
  obtain ⟨middle, ⟨earlier, rfl⟩, kept, holds⟩ := inner.allChoices choices
  obtain ⟨final, ⟨later, reached⟩, result⟩ := (rest _ kept holds).allChoices (choices.drop earlier)
  exact ⟨final, ⟨earlier + later, by simpa [execute_add] using reached⟩, result⟩

-- An instruction's postcondition describes its successor completely. Of its frame, the walk
-- only needs the equality linking the code of the two states.
theorem Block.thenStep {s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (step : Block t c₁ P) (rest : ∀ next, next.code = t.code → P next → Block s c Q next) :
    Block s c Q t :=
  Block.then step fun next kept => rest next kept.sameCode

-- A loop whose head is `t`, as a block of its own. Each pass is the rest of that block from the
-- state the last pass ended in.
theorem Block.loop {t : MachineState} {c : Changes} {exit : MachineState → Prop}
    (invariant : MachineState → Prop) (measure : MachineState → Nat) (holds : invariant t)
    (body : ∀ current, current.Except t c → invariant current →
      Block t c (fun next => invariant next ∧ measure next < measure current ∨ exit next) current) :
    Block t c exit := by
  suffices loop : ∀ bound current, measure current = bound → current.Except t c → invariant current →
      Block t c exit current from
    loop (measure t) t rfl Internal.MachineState.Except.refl holds
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    intro current eq same inv
    exact Block.then (body current same inv) fun next kept outcome =>
      match outcome with
      | .inl ⟨again, smaller⟩ => ih (measure next) (eq ▸ smaller) next rfl kept again
      | .inr out => Block.done out kept

-- Preserve `.done` and `inner.then` when Lean resolves the name from the execution proof.
namespace Changes.Block
export Rivet.Block (done «then» thenStep loop)
end Changes.Block

/-- A contract independent of a particular implementation. The initial state and its
precondition determine which registers and regions may differ on exit. -/
structure Effect where
  requires : MachineState → Prop := fun _ => True
  changes : ∀ s, «requires» s → Changes
  ensures : MachineState → MachineState → Prop

/-- Discharge the precondition once, before stepping. The frame and postcondition
stay relative to the original state throughout the proof. -/
abbrev Effect.Block (start : MachineState) (effect : Effect) : Prop :=
  ∀ pre : effect.requires start, Changes.Block start (effect.changes start pre) (effect.ensures start)

export Effect (Block)

/-- The effect includes its own exit condition, for example a return address. -/
def Effect.from (e : Effect) (code : Code) (entry : BitVec 64) : Prop :=
  ∀ (s : MachineState) (_loaded : s.Holds code) (_pc : s.status = .running entry), Block s e

/-- Bind a reusable effect to code with a fixed exit. -/
def Effect.at (e : Effect) (code : Code) (entry exit : BitVec 64) : Prop :=
  Effect.from { e with ensures := fun s t => t.status = .running exit ∧ e.ensures s t } code entry

/-- One pass. The predicate on the starting state selects the exit or the back edge. -/
def Effect.branch (e : Effect) (code : Code) (head exit : BitVec 64) (stop : MachineState → Prop) : Prop :=
  Effect.from { e with ensures := fun s t =>
    (¬ stop s ∧ t.status = .running head ∧ e.ensures s t) ∨
    (stop s ∧ t.status = .running exit ∧ e.ensures s t) } code head

end Rivet
