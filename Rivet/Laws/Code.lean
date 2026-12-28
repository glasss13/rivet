module
public import Rivet.Interpreter.Machine
import Rivet.Laws.Memory
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Decode
@[expose] public section
namespace Rivet

abbrev InstructionAt (code : Code) (address : BitVec 64) (length : Nat) (operation : Op) : Prop :=
  code.fetch address = some (length, operation)

def MachineState.Holds (s : MachineState) (code : Code) : Prop :=
  ∀ address byte, code address = some byte → s.code address = some byte

namespace Internal

theorem MachineState.Holds.of_eq {t u : MachineState} {code : Code} (same : t.code = u.code)
    (holds : u.Holds code) : t.Holds code :=
  fun address byte fetched => same ▸ holds address byte fetched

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

private theorem outside {s : MachineState} {test : Access → Bool}
    (plain : ∀ access, test access = true → access.executable = false)
    (allowed : permits s.kernel test base size = true) (exec : (s.kernel.access address).executable = true) :
    ¬(base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + size) := fun inside => by
  simp [plain _ ((Internal.permits_iff.mp allowed).2 address inside.1 inside.2)] at exec

private theorem storeKept {s : MachineState} {memory : Memory} {test : Access → Bool}
    (plain : ∀ access, test access = true → access.executable = false)
    (allowed : permits s.kernel test base size = true) (exec : (s.kernel.access address).executable = true) :
    memory.storeBytes base size bytes address = memory address := by
  simp [Memory.storeBytes, outside plain allowed exec]

private theorem accessKept {s : MachineState} {test : Access → Bool}
    (plain : ∀ access, test access = true → access.executable = false)
    (allowed : permits s.kernel test base size = true) (noExec : access.executable = false) :
    ((s.kernel.setAccess base size access).access address).executable = (s.kernel.access address).executable := by
  by_cases exec : (s.kernel.access address).executable
  · simp [Kernel.setAccess, outside plain allowed exec]
  · simp only [Kernel.setAccess] at *
    split <;> simp_all

private theorem keptByte {s : MachineState} {memory : Memory}
    (allowed : permits s.kernel Access.writable base size = true)
    (exec : (s.kernel.access address).executable = true) :
    memory.storeBytes base size bytes address = memory address :=
  storeKept (fun access writable => by cases access <;> simp_all [Access.writable, Access.executable]) allowed exec

private theorem slicesKept {s : MachineState} {memory : Memory} {bytes : List (Fin 256)}
    {slices : List (BitVec 64 × Nat)}
    (allowed : (slices.all fun slice => permits s.kernel Access.writable slice.1 slice.2) = true)
    (exec : (s.kernel.access address).executable = true) :
    storeSlices memory bytes slices address = memory address := by
  induction slices generalizing memory bytes with
  | nil => rfl
  | cons slice rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    rw [storeSlices, ih allowed.2, keptByte allowed.1 exec]

private abbrev Kept (t s : MachineState) (address : BitVec 64) : Prop :=
  (t.kernel.access address).executable = (s.kernel.access address).executable ∧
    ((s.kernel.access address).executable = true → t.memory address = s.memory address)

private theorem operandKept (s : MachineState) (dest : Operand) (value : BitVec width.bits)
    (allowed : s.canWrite width dest = true) : Kept (s.writeOperand width dest value) s address := by
  unfold MachineState.writeOperand
  cases dest <;> simp [Kept, MachineState.writeRegister, MachineState.writeMemory]
  exact keptByte (by simpa [MachineState.canWrite] using allowed)

private theorem Kept.ite {c : Prop} [Decidable c] {t u s : MachineState} (yes : c → Kept t s address)
    (no : ¬c → Kept u s address) : Kept (if c then t else u) s address := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem noExec (protection : Access.ofProtection p = some access) : access.executable = false := by
  grind [Access.ofProtection, Access.executable]

private theorem plainKept (access : Access) (plain : (!access.executable) = true) : access.executable = false := by
  simpa using plain

private theorem unmappedPlain (access : Access) (unmapped : (access == .unmapped) = true) :
    access.executable = false := by
  cases access <;> simp_all [Access.executable]

private theorem mmapFresh
    (kept : ¬(fixed && mmapFits size offset base &&
      !permits kernel (fun access => !access.executable) base size) = true)
    (placed : (mmapFits size offset chosen &&
      if fixed then chosen == base else permits kernel (· == .unmapped) chosen size) = true) :
    permits kernel (fun access => !access.executable) chosen size = true := by
  cases fixed
  · obtain ⟨fits, free⟩ := Internal.permits_iff.mp (by simpa using (Bool.and_eq_true _ _ |>.mp placed).2)
    exact Internal.permits_iff.mpr ⟨fits, fun address low high => by
      simp [unmappedPlain _ (free address low high)]⟩
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at placed
    obtain ⟨fits, rfl⟩ := placed
    simpa [fits] using kept

private theorem stepOp_kept : Kept (stepOp op pc s flags) s address := by
  cases op
  case' syscall =>
    simp only [stepOp]
    refine Kept.ite (fun _ => ?_) fun _ => Kept.ite (fun _ => ?_) fun _ => Kept.ite (fun _ => ?_) fun _ =>
      Kept.ite (fun _ => ?mmap) fun _ => Kept.ite (fun _ => ?mprotect) fun _ =>
      Kept.ite (fun _ => ?munmap) fun _ => Kept.ite (fun _ => ?mremap) fun _ => Kept.ite (fun _ => ?brk) fun _ => ?_
    case mmap =>
      split
      next access protection =>
        exact Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun kept =>
          Kept.ite (fun placed =>
            ⟨accessKept plainKept (mmapFresh kept placed) (noExec protection),
              storeKept (bytes := fun _ => 0) plainKept (mmapFresh kept placed)⟩) fun _ => ⟨by
            dsimp only
            split
            · exact accessKept plainKept (by simp_all) rfl
            · rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩
      next => exact ⟨rfl, fun _ => rfl⟩
    case mprotect =>
      split
      next access protection =>
        exact Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
          Kept.ite (fun allowed => Kept.ite (fun _ =>
            ⟨accessKept (fun _ h => by simp_all) (Bool.and_eq_true _ _ |>.mp allowed).2 (noExec protection),
              fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩
      next => exact ⟨rfl, fun _ => rfl⟩
    case munmap =>
      exact Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => Kept.ite (fun allowed => Kept.ite (fun _ =>
        ⟨accessKept (fun _ h => by simp_all) allowed rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩)
        fun _ => ⟨rfl, fun _ => rfl⟩
    case mremap =>
      refine Kept.ite (fun allowed => ?_) fun _ => ⟨rfl, fun _ => rfl⟩
      have old := (Bool.and_eq_true _ _ |>.mp allowed).2
      refine Kept.ite (fun stays => ?_) fun _ => Kept.ite (fun moves => ?_) fun _ => ⟨rfl, fun _ => rfl⟩
      · have free := (Bool.and_eq_true _ _ |>.mp stays).2
        exact ⟨accessKept unmappedPlain free rfl, storeKept (bytes := fun _ => 0) unmappedPlain free⟩
      · have free := (Bool.and_eq_true _ _ |>.mp moves).2
        refine ⟨?_, storeKept unmappedPlain free⟩
        have moved := accessKept (address := address) unmappedPlain free (access := .readWrite) rfl
        have released := accessKept (address := address) (access := .unmapped) (fun _ h => by simp_all [Access.executable]) old rfl
        simp only [Kernel.setAccess] at moved released ⊢
        split <;> simp_all
    case brk =>
      refine Kept.ite (fun allowed => ?_) fun _ => ⟨rfl, fun _ => rfl⟩
      obtain ⟨_, moves⟩ := Bool.and_eq_true _ _ |>.mp allowed
      split at moves
      · next grows =>
        exact ⟨accessKept unmappedPlain moves (by simp [grows, Access.executable]),
          storeKept (bytes := fun _ => 0) unmappedPlain moves⟩
      · next shrinks =>
        have moves := (Bool.and_eq_true _ _ |>.mp moves).2
        exact ⟨accessKept plainKept moves (by simp [shrinks, Access.executable]),
          storeKept (bytes := fun _ => 0) plainKept moves⟩
  all_goals try simp only [stepOp, MachineState.binary, next, MachineState.writeRegister, MachineState.writeMemory]
  all_goals repeat' first
    | (apply Kept.ite <;> intro)
    | exact ⟨rfl, fun _ => rfl⟩
    | exact ⟨rfl, keptByte (by assumption)⟩
    | exact ⟨rfl, keptByte (Bool.and_eq_true _ _ |>.mp (by assumption)).2⟩
    | exact ⟨rfl, slicesKept (Bool.and_eq_true _ _ |>.mp (by assumption)).2⟩
    | apply operandKept
    | split
  all_goals grind [MachineState.canWrite]

private theorem stepOp_code : (stepOp op pc s flags).code = s.code := by
  funext address
  obtain ⟨kernel, memory⟩ := stepOp_kept (op := op) (pc := pc) (s := s) (flags := flags) (address := address)
  unfold MachineState.code
  rw [kernel]
  split <;> simp_all

theorem MachineState.code_step (s : MachineState) (choice : ArbitraryValues) : (step s choice).code = s.code := by
  unfold Rivet.step
  split <;> try rfl
  split <;> first | exact stepOp_code | rfl

end Internal

end Rivet
