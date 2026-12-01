module
public import Rivet.Interpreter.Machine
import Rivet.Laws.Memory
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Decode
-- The code a state holds, and its executable bytes kept by every step.
@[expose] public section
namespace Rivet

abbrev InstructionAt (code : Code) (address : BitVec 64) (length : Nat) (operation : Op) : Prop :=
  code.fetch address = some (length, operation)

-- Every byte of `code` is an executable byte of `s`.
def MachineState.Holds (s : MachineState) (code : Code) : Prop :=
  ∀ address byte, code address = some byte → s.code address = some byte

theorem MachineState.Holds.refl {s : MachineState} : s.Holds s.code := fun _ _ same => same

theorem MachineState.Holds.trans {t u : MachineState} {code : Code} (later : t.Holds u.code)
    (earlier : u.Holds code) : t.Holds code :=
  fun address byte fetched => later address byte (earlier address byte fetched)

theorem MachineState.Holds.fetch {s : MachineState} {code : Code} {address : BitVec 64} {length : Nat}
    {op : Op} (holds : s.Holds code) (fetched : code.fetch address = some (length, op)) :
    s.code.fetch address = some (length, op) := by
  suffices read : ∀ fuel offset front,
      Code.fetch.read code address fuel offset front = some (length, op) →
      Code.fetch.read s.code address fuel offset front = some (length, op) from read _ _ _ fetched
  intro fuel
  induction fuel with
  | zero => simp [Code.fetch.read]
  | succ fuel ih =>
    intro offset front h
    cases hb : code (address + BitVec.ofNat 64 offset) with
    | none => simp [Code.fetch.read, hb] at h
    | some byte =>
      simp [Code.fetch.read, hb, holds _ _ hb] at h ⊢
      cases reply : feed front byte <;> rw [reply] at h <;> first | exact h | exact ih _ _ h

private theorem code_some {s : MachineState} {address : BitVec 64} {byte : Fin 256} :
    s.code address = some byte ↔ s.kernel.access address = .readExec ∧ s.memory address = byte := by
  cases access : s.kernel.access address <;>
    simp [MachineState.code, Kernel.executable, Access.executable, access]

private theorem keptByte {s : MachineState} (allowed : permits s.kernel.writable base size = true)
    (exec : s.kernel.access address = .readExec) :
    s.memory.storeBytes base size bytes address = s.memory address := by
  unfold Memory.storeBytes
  split
  next h =>
    have := (Internal.permits_iff.mp allowed).2 address h.1 h.2
    simp [Kernel.writable, exec, Access.writable] at this
  next => rfl

private theorem operandKept (s : MachineState) (dest : Operand) (value : BitVec 64)
    (allowed : s.canWrite dest = true) (exec : s.kernel.access address = .readExec)
    (same : s.memory address = byte) :
    (s.writeOperand64 dest value).kernel.access address = .readExec ∧
    (s.writeOperand64 dest value).memory address = byte := by
  cases dest <;> simp [MachineState.writeOperand64, MachineState.write, MachineState.writeMemory, exec, same]
  exact (keptByte (by simpa [MachineState.canWrite] using allowed) exec).trans same

private theorem canWrite_lea {s : MachineState} {d : Operand} (h : validLea d = true) : s.canWrite d = true := by
  cases d <;> simp_all [validLea, MachineState.canWrite]

private theorem canWrite_shift {s : MachineState} {d : Operand} {n : Nat} (h : validShift d n = true) : s.canWrite d = true := by
  cases d <;> simp_all [validShift, MachineState.canWrite]

private theorem canWrite_cmov {s : MachineState} {d src : Operand} (h : validConditionalMove d src = true) : s.canWrite d = true := by
  cases d <;> simp_all [validConditionalMove, MachineState.canWrite]

private theorem stepOp_holds : (stepOp op pc s flags).Holds s.code := by
  intro address byte fetched
  obtain ⟨exec, value⟩ := code_some.mp fetched
  rw [code_some]
  cases op <;> simp only [stepOp, MachineState.binary, next, MachineState.write, MachineState.writeMemory]
  all_goals repeat' first
    | exact ⟨exec, value⟩
    | exact ⟨exec, (keptByte (by assumption) exec).trans value⟩
    | apply operandKept _ _ _ _ exec value
    | split
  all_goals try simp only [validImul, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  all_goals grind [canWrite_lea, canWrite_shift, canWrite_cmov]

-- No step changes an executable byte.
theorem MachineState.Holds.step {s : MachineState} (flags : FlagValues) : (step s flags).Holds s.code := by
  unfold Rivet.step
  split <;> try exact .refl
  split <;> first | exact stepOp_holds | exact .refl

end Rivet
