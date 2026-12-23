module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.World
public import Rivet.Laws.Memory
public import Rivet.Laws.Operands
public import Rivet.Laws.Changes
import all Rivet.Laws.World
@[expose] public section
namespace Rivet

-- Execution resumes at `current`, but the frame is measured from `start`.
structure Internal.Reaches (start : MachineState) (changes : Changes) (post : MachineState → Prop)
    (world : World := .any) (current : MachineState := start) : Prop where
  private mk ::
  private allChoices : ∀ choices : ArbitraryChoices, world.Admits current choices → ∃ final,
    (∃ steps, execute steps current choices = final) ∧ final.SameExcept start changes ∧ post final

theorem Internal.Reaches.unconditional {s t : MachineState} {c : Changes} {Q : MachineState → Prop}
    (h : Internal.Reaches s c Q .any t) (world : World) : Internal.Reaches s c Q world t :=
  ⟨fun choices _ => h.allChoices choices (by intro n; unfold World.Allows; intros; trivial)⟩

-- Block.of_step supplies code preservation once for all instructions.
private abbrev MachineState.SameExceptCode (t s : MachineState) (c : Changes) : Prop :=
  t.code = s.code → t.SameExcept s c

private theorem Block.of_stepIn {world : World} {c : Changes} {post : MachineState → Prop}
    (kept : ∀ final, post final → final.SameExceptCode initial c)
    (transition : ∀ choice, world.Allows initial (step initial choice) → post (step initial choice)) :
    Internal.Reaches initial c post world := by
  constructor
  intro choices h
  have result := transition (choices 0) (by simpa only [execute_zero] using h 0)
  exact ⟨_, ⟨1, by rw [execute_succ, execute_zero]⟩,
    kept _ result (Internal.MachineState.code_step initial _), result⟩

private theorem Block.of_step {c : Changes} {post : MachineState → Prop}
    (kept : ∀ final, post final → final.SameExceptCode initial c)
    (transition : ∀ choice, post (step initial choice)) :
    Internal.Reaches initial c post :=
  Block.of_stepIn kept fun choice _ => transition choice

variable {world : World}

theorem Block.done {s t : MachineState} {c : Changes} {Q : MachineState → Prop}
    (post : Q t := by rivet_known) (kept : t.SameExcept s c := by rivet_known) : Internal.Reaches s c Q world t :=
  ⟨fun choices _ => ⟨t, ⟨0, execute_zero t choices⟩, kept, post⟩⟩

-- Only the final state must respect the outer frame. An inner block can make temporary changes.
theorem Block.then {t₀ s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    {w : World} (inner : Internal.Reaches t₀ c₁ P w t)
    (rest : ∀ next, next.SameExcept t₀ c₁ → P next → Internal.Reaches s c Q world next := by
      intro next kept post
      exact Block.done post)
    (valid : w = world ∨ w = .any := by first | exact .inl rfl | exact .inr rfl) :
    Internal.Reaches s c Q world t := by
  constructor
  intro choices admitted
  have useInner : Internal.Reaches t₀ c₁ P world t := by
    rcases valid with rfl | rfl
    · exact inner
    · exact inner.unconditional world
  obtain ⟨middle, ⟨earlier, rfl⟩, kept, holds⟩ := useInner.allChoices choices admitted
  obtain ⟨final, ⟨later, reached⟩, result⟩ :=
    (rest _ kept holds).allChoices (choices.drop earlier) (admitted.drop earlier)
  exact ⟨final, ⟨earlier + later, by simpa [execute_add] using reached⟩, result⟩

-- A step describes the whole successor, so the walk needs only code equality from its frame.
theorem Internal.Block.thenStep {s t : MachineState} {c₁ c : Changes} {P Q : MachineState → Prop}
    (step : Internal.Reaches t c₁ P world)
    (rest : ∀ next, next.code = t.code → P next → Internal.Reaches s c Q world next) :
    Internal.Reaches s c Q world t :=
  Block.then step fun next kept => rest next kept.sameCode

-- Tactics write the current state out field by field, so a step computes the next one instead of introducing it.
def Internal.Walks (code : Code) (s : MachineState) (c : Changes) (Q : MachineState → Prop) (world : World)
    (t : MachineState) : Prop :=
  t.code = code → Internal.Reaches s c Q world t

theorem Internal.Walks.of_fields (code : Code) (s : MachineState) (c : Changes) (Q : MachineState → Prop) (world : World)
    (t : MachineState) (registers : Reg → BitVec 64) (xmm : Xmm → BitVec 128) (sign zero carry overflow : Bool)
    (memory : Memory) (kernel : Kernel) (files : FileSystem) (status : ExecutionStatus)
    (hr : t.registers = registers) (hx : t.xmmRegisters = xmm) (hs : t.signFlag = sign)
    (hz : t.zeroFlag = zero) (hc : t.carryFlag = carry) (ho : t.overflowFlag = overflow) (hm : t.memory = memory)
    (hk : t.kernel = kernel) (hf : t.files = files) (ht : t.status = status)
    (rest : Walks code s c Q world ⟨registers, xmm, sign, zero, carry, overflow, memory, kernel, files, status⟩) :
    Walks code s c Q world t := by
  subst hr hx hs hz hc ho hm hk hf ht; exact rest

theorem Internal.Walks.name (code : Code) (s : MachineState) (c : Changes) (Q : MachineState → Prop) (world : World)
    (t : MachineState) (rest : ∀ next : MachineState, next.registers = t.registers → next.xmmRegisters = t.xmmRegisters →
      next.signFlag = t.signFlag → next.zeroFlag = t.zeroFlag → next.carryFlag = t.carryFlag →
      next.overflowFlag = t.overflowFlag → next.memory = t.memory → next.kernel = t.kernel →
      next.files = t.files → next.status = t.status → next.code = code → Reaches s c Q world next) :
    Walks code s c Q world t :=
  rest t rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Block.loop {t : MachineState} {c : Changes} {exit : MachineState → Prop}
    (invariant : MachineState → Prop) (measure : MachineState → Nat) (initial : invariant t)
    (body : ∀ current, current.SameExcept t c → invariant current →
      Internal.Reaches t c (fun next => invariant next ∧ measure next < measure current ∨ exit next) world current) :
    Internal.Reaches t c exit world := by
  suffices loop : ∀ bound current, measure current = bound → current.SameExcept t c → invariant current →
      Internal.Reaches t c exit world current from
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

/-- From a valid entry, every run allowed by `world` reaches the postcondition in finitely many steps. -/
def Block (entry : MachineState → Prop) (e : Effect) (world : World := .any) : Prop :=
  ∀ s, (entry : entry s) → (pre : e.requires s) →
    Internal.Reaches s (e.changes s pre) (e.ensures s) world

end Rivet
