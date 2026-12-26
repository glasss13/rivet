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

structure Syscall where
  number : BitVec 64
  arg1 : BitVec 64
  arg2 : BitVec 64
  arg3 : BitVec 64
  arg4 : BitVec 64
  arg5 : BitVec 64
  arg6 : BitVec 64

@[rivet] def MachineState.syscall (s : MachineState) : Syscall :=
  ⟨s.registers .rax, s.registers .rdi, s.registers .rsi, s.registers .rdx,
   s.registers .r10, s.registers .r8, s.registers .r9⟩

structure World where
  allows : FileSystem → Syscall → BitVec 64 → Prop := fun _ _ _ => True

@[rivet] abbrev World.any : World := {}

def World.AllowsStep (world : World) (s t : MachineState) : Prop :=
  ∀ address length, s.status = .running address → InstructionAt s.code address length .syscall →
    ∀ pc, t.status = .running pc → world.allows s.files s.syscall (t.registers .rax)

def World.Admits (world : World) (s : MachineState) (choices : ArbitraryChoices) : Prop :=
  ∀ n, let current := execute n s choices
       world.AllowsStep current (step current (choices n))

private theorem World.Admits.drop {world : World} {s : MachineState} {choices : ArbitraryChoices}
    (h : world.Admits s choices) (n : Nat) :
    world.Admits (execute n s choices) (choices.drop n) := by
  intro i
  simpa only [execute_add, ArbitraryChoices.drop, Nat.add_comm] using h (n + i)

end Rivet
