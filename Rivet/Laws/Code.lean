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

-- Laws Rivet's tactics build proofs with. Proofs never name them.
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

private theorem storeKept {s : MachineState} {test : Access → Bool}
    (plain : ∀ access, test access = true → access.executable = false)
    (allowed : permits s.kernel test base size = true) (exec : (s.kernel.access address).executable = true) :
    s.memory.storeBytes base size bytes address = s.memory address := by
  simp [Memory.storeBytes, outside plain allowed exec]

private theorem accessKept {s : MachineState} {test : Access → Bool}
    (plain : ∀ access, test access = true → access.executable = false)
    (allowed : permits s.kernel test base size = true) (noExec : access.executable = false) :
    ((s.kernel.setAccess base size access).access address).executable = (s.kernel.access address).executable := by
  by_cases exec : (s.kernel.access address).executable
  · simp [Kernel.setAccess, outside plain allowed exec]
  · simp only [Kernel.setAccess] at *
    split <;> simp_all

private theorem keptByte {s : MachineState} (allowed : permits s.kernel Access.writable base size = true)
    (exec : (s.kernel.access address).executable = true) :
    s.memory.storeBytes base size bytes address = s.memory address :=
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
    rw [storeSlices, ih allowed.2]
    have plain (access : Access) (writable : access.writable = true) : access.executable = false := by
      cases access <;> simp_all [Access.writable, Access.executable]
    simp [Memory.storeBytes, outside plain allowed.1 exec]

-- What the kernel says is executable is kept, and so is the byte at `address` when it is executable.
private abbrev Kept (t s : MachineState) (address : BitVec 64) : Prop :=
  (t.kernel.access address).executable = (s.kernel.access address).executable ∧
    ((s.kernel.access address).executable = true → t.memory address = s.memory address)

private theorem operandKept (s : MachineState) (dest : Operand) (value : BitVec 64)
    (allowed : s.canWrite dest = true) : Kept (s.writeOperand64 dest value) s address := by
  cases dest <;> simp [Kept, MachineState.writeOperand64, MachineState.writeRegister, MachineState.writeMemory]
  exact keptByte (by simpa [MachineState.canWrite] using allowed)

private theorem canWrite_lea {s : MachineState} {d : Operand} (h : validLea d = true) : s.canWrite d = true := by
  cases d <;> simp_all [validLea, MachineState.canWrite]

private theorem canWrite_shift {s : MachineState} {d n : Operand} (h : validShift d n = true) : s.canWrite d = true := by
  cases d <;> simp_all [validShift, MachineState.canWrite]

private theorem canWrite_cmov {s : MachineState} {d src : Operand} (h : validConditionalMove d src = true) : s.canWrite d = true := by
  cases d <;> simp_all [validConditionalMove, MachineState.canWrite]

private theorem canWrite_movsx {s : MachineState} {d src : Operand} (h : validMovsx d src = true) : s.canWrite d = true := by
  cases d <;> simp_all [validMovsx, MachineState.canWrite]

private theorem canWrite_accumulator {s : MachineState} {w : Width} : s.canWrite w.accumulator = true := by
  cases w <;> simp [Width.accumulator, MachineState.canWrite]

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

-- Where `mmap` maps, unless it faulted, is never code: free, or, `fixed`, what it was asked to replace.
private theorem mmapFresh {c : Prop} [Decidable c]
    (kept : ¬(fixed && mmapFits size offset base &&
      !permits kernel (fun access => !access.executable) base size) = true)
    (fresh : ¬0xfffffffffffff001#64 ≤ (if mmapReturns kernel fixed base size offset chosen = true then chosen
      else if c then 0xffffffffffffffea#64 else 0xfffffffffffffff4#64)) :
    permits kernel (fun access => !access.executable)
      (if mmapReturns kernel fixed base size offset chosen = true then chosen
        else if c then 0xffffffffffffffea#64 else 0xfffffffffffffff4#64) size = true := by
  by_cases allowed : mmapReturns kernel fixed base size offset chosen = true
  · simp only [allowed, ↓reduceIte] at fresh ⊢
    simp only [mmapReturns, syscallError, fresh, decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_true] at allowed
    cases fixed
    · obtain ⟨fits, free⟩ := Internal.permits_iff.mp (by simpa using allowed.2)
      exact Internal.permits_iff.mpr ⟨fits, fun address low high => by
        simp [unmappedPlain _ (free address low high)]⟩
    · simp only [↓reduceIte, beq_iff_eq] at allowed
      obtain ⟨fits, rfl⟩ := allowed
      simpa [fits] using kept
  · simp only [allowed, Bool.false_eq_true, ↓reduceIte] at fresh
    split at fresh <;> simp at fresh

private theorem stepOp_kept : Kept (stepOp op pc s flags) s address := by
  cases op
  case syscall =>
    simp only [stepOp]
    refine Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
        Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
        Kept.ite (fun allowed => ⟨rfl, keptByte allowed⟩) fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => ?mmap) fun _ => Kept.ite (fun _ => ?mprotect) fun _ =>
      Kept.ite (fun _ => ?munmap) fun _ => Kept.ite (fun _ => ?brk) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
        Kept.ite (fun allowed => Kept.ite (fun _ =>
        ⟨rfl, keptByte (Bool.and_eq_true _ _ |>.mp allowed).2⟩) fun _ => ⟨rfl, fun _ => rfl⟩)
        fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
        Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
        Kept.ite (fun allowed => ⟨rfl, slicesKept (Bool.and_eq_true _ _ |>.mp allowed).2⟩)
        fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
        Kept.ite (fun _ => ?lseek) fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun allowed => Kept.ite (fun _ =>
        ⟨rfl, keptByte (Bool.and_eq_true _ _ |>.mp allowed).2⟩) fun _ => ⟨rfl, fun _ => rfl⟩)
        fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      Kept.ite (fun _ => ?openFile) fun _ =>
      Kept.ite (fun _ => Kept.ite (fun allowed => ⟨rfl, keptByte (Bool.and_eq_true _ _ |>.mp allowed).2⟩)
        fun _ => ⟨rfl, fun _ => rfl⟩) fun _ =>
      ⟨rfl, fun _ => rfl⟩
    case openFile =>
      split
      · split
        · exact ⟨rfl, fun _ => rfl⟩
        · exact Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
    case lseek =>
      split
      · exact Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
    case mmap =>
      split
      next access protection =>
        exact Kept.ite (fun _ => Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun kept =>
          Kept.ite (fun _ => ⟨rfl, fun _ => rfl⟩) fun fresh =>
          ⟨accessKept plainKept (mmapFresh kept fresh) (noExec protection),
            storeKept (bytes := fun _ => 0) plainKept (mmapFresh kept fresh)⟩) fun _ => ⟨rfl, fun _ => rfl⟩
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
  all_goals simp only [stepOp, MachineState.binary, next, MachineState.writeRegister, MachineState.writeMemory]
  all_goals repeat' first
    | exact ⟨rfl, fun _ => rfl⟩
    | exact ⟨rfl, keptByte (by assumption)⟩
    | exact ⟨rfl, keptByte (Bool.and_eq_true _ _ |>.mp (by assumption)).2⟩
    | apply operandKept
    | split
  all_goals try simp only [validImul, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  all_goals grind [canWrite_lea, canWrite_shift, canWrite_cmov, canWrite_movsx, canWrite_accumulator]

private theorem stepOp_code : (stepOp op pc s flags).code = s.code := by
  funext address
  obtain ⟨kernel, memory⟩ := stepOp_kept (op := op) (pc := pc) (s := s) (flags := flags) (address := address)
  unfold MachineState.code
  rw [kernel]
  split <;> simp_all

-- No step changes the code: none changes which bytes are executable, and none writes an executable byte.
theorem MachineState.code_step (s : MachineState) (choice : ArbitraryValues) : (step s choice).code = s.code := by
  unfold Rivet.step
  split <;> try rfl
  split <;> first | exact stepOp_code | rfl

end Internal

end Rivet
