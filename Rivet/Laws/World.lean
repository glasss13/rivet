module
public import Rivet.Laws.Code
public import Rivet.Laws.SimpSet
import all Rivet.Interpreter.Machine
@[expose] public section
namespace Rivet

private theorem execute_add (firstSteps secondSteps : Nat) (state : MachineState)
    {choices : ArbitraryChoices} :
    execute (firstSteps + secondSteps) state choices =
      execute secondSteps (execute firstSteps state choices) (choices.drop firstSteps) := by
  induction firstSteps generalizing state choices with
  | zero => rw [Nat.zero_add, execute]; rfl
  | succ firstSteps inductionHypothesis =>
    rw [Nat.succ_add, execute, execute, inductionHypothesis]; rfl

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
  simpa only [execute_add, ArbitraryChoices.drop, Nat.add_comm] using h (n + i)

end Rivet
