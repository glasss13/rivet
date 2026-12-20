module
public import Rivet.Laws.Code
public import Rivet.Laws.SimpSet
import all Rivet.Interpreter.Machine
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

structure World where
  writeError : FileSystem → BitVec 32 → BitVec 64 → Prop := fun _ _ _ => True

@[rivet] abbrev World.any : World := {}

def World.Allows (world : World) (s t : MachineState) : Prop :=
  ∀ address length, s.status = .running address → InstructionAt s.code address length .syscall →
    (s.registers .rax = 1#64 ∨ s.registers .rax = 20#64) →
    t.status ≠ .fault → syscallError (t.registers .rax) = true →
    s.files.writable ((s.registers .rdi).setWidth 32) = true →
    world.writeError s.files ((s.registers .rdi).setWidth 32) (t.registers .rax)

def World.Admits (world : World) (s : MachineState) (choices : ArbitraryChoices) : Prop :=
  ∀ n, let current := execute n s choices
       world.Allows current (step current (choices n))

private theorem World.Admits.drop {world : World} {s : MachineState} {choices : ArbitraryChoices}
    (h : world.Admits s choices) (n : Nat) :
    world.Admits (execute n s choices) (choices.drop n) := by
  intro i
  simpa only [execute_add, ArbitraryChoices.drop] using h (n + i)

end Rivet
