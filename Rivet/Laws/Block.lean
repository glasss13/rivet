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
structure Internal.Reaches (start : MachineState) (changes : Changes) (post : MachineState → Prop)
    (current : MachineState := start) : Prop where
  private mk ::
  private allChoices : ∀ choices : ArbitraryChoices, ∃ final,
    (∃ steps, execute steps current choices = final) ∧ final.SameExcept start changes ∧ post final

-- `t.SameExcept s c`, the code aside: what an instruction's writes leave alone. That the code of `t` is the
-- code of `s` is the step's to say, of every instruction at once.
private abbrev MachineState.SameExceptCode (t s : MachineState) (c : Changes) : Prop :=
  t.code = s.code → t.SameExcept s c

private theorem Block.of_step {c : Changes} {post : MachineState → Prop}
    (kept : ∀ final, post final → final.SameExceptCode initial c)
    (transition : ∀ choice, post (step initial choice)) :
    Internal.Reaches initial c post :=
  ⟨fun choices => ⟨step initial (choices 0), ⟨1, by rw [execute_succ, execute_zero]⟩,
    kept _ (transition (choices 0)) (Internal.MachineState.code_step initial _), transition (choices 0)⟩⟩

-- `done` and `then` prove a block from a state `t` it has reached, so they also apply at its start.
-- `done` proves `Q` and the change by reading `t` back to `s`, unless given proofs.

theorem Block.done {s t : MachineState} {c : Changes} {Q : MachineState → Prop}
    (post : Q t := by rivet_known) (kept : t.SameExcept s c := by rivet_known) : Internal.Reaches s c Q t :=
  ⟨fun choices => ⟨t, ⟨0, execute_zero t choices⟩, kept, post⟩⟩

-- A nested block from `t` (whose own start is `t₀`, usually `t`), then the rest of this block from
-- every state it can end in, knowing what the nested block left alone. The nested block may change
-- anything on the way: only this block's end is compared with its start.
theorem Block.then {t₀ s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (inner : Internal.Reaches t₀ c₁ P t)
    (rest : ∀ next, next.SameExcept t₀ c₁ → P next → Internal.Reaches s c Q next := by
      intro next kept post
      exact Block.done post) :
    Internal.Reaches s c Q t := by
  constructor
  intro choices
  obtain ⟨middle, ⟨earlier, rfl⟩, kept, holds⟩ := inner.allChoices choices
  obtain ⟨final, ⟨later, reached⟩, result⟩ := (rest _ kept holds).allChoices (choices.drop earlier)
  exact ⟨final, ⟨earlier + later, by simpa [execute_add] using reached⟩, result⟩

-- An instruction's postcondition describes its successor completely. Of its frame, the walk
-- only needs the equality linking the code of the two states.
theorem Internal.Block.thenStep {s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (step : Internal.Reaches t c₁ P) (rest : ∀ next, next.code = t.code → P next → Internal.Reaches s c Q next) :
    Internal.Reaches s c Q t :=
  Block.then step fun next kept => rest next kept.sameCode

-- A loop whose head is `t`, as a block of its own. Each pass is the rest of that block from the
-- state the last pass ended in.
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

/-- Require this effect to end at a particular address. -/
abbrev Effect.endingAt (e : Effect) (pc : BitVec 64) : Effect :=
  { e with ensures := fun s t => t.status = .running pc ∧ e.ensures s t }

/-- Prove the effect in every state satisfying the entry predicate. -/
def Block (entry : MachineState → Prop) (e : Effect) : Prop :=
  ∀ s, (entry : entry s) → (pre : e.requires s) →
    Internal.Reaches s (e.changes s pre) (e.ensures s)

end Rivet
