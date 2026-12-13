module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.Code
public import Rivet.Laws.Memory
-- What a block may change, and what it means for one state to be another except for that.
@[expose] public section
namespace Rivet

-- A block lists the registers, vector registers and regions it may change.
-- The kernel and files each have one flag.
structure Changes where
  registers : List Reg := []
  xmm : List Xmm := []
  memory : List Region := []
  kernel : Bool := false
  files : Bool := false
  unrestricted : Bool := false

abbrev Changes.all : Changes := { unrestricted := true }

-- A possible store names only bytes in the address space. Like storeBytes it never
-- wraps. The instruction still checks permission for the full requested length.
def Internal.Region.written (p : BitVec 64) (n : Nat) : Region :=
  Internal.Region.root p (min n (2^64 - p.toNat)) (by have := p.isLt; omega)

-- What writing an operand changes: its whole 64-bit register, or the bytes it stores.
def Operand.changes (operand : Operand) (state : MachineState) : Changes :=
  match operand with
  | .reg8 register | .reg16 register | .reg32 register => { registers := [register.parent] }
  | .reg64 register => { registers := [register] }
  | .memory width address =>
    { memory := [Internal.Region.written (address.evaluate state.registers) width.bytes] }
  | .immediate _ => {}

-- Closes a goal that, with every value read back to the block's start, is a hypothesis or has two
-- equal sides. Rivet's own: `Block.done` and `rivet_call` use it, and it starts no arithmetic.
syntax (name := Internal.rivetKnown) "rivet_known" : tactic

-- `t` is `s` except for `c`. Whatever `c` is, the code of `t` is the code of `s`: no instruction
-- changes it. Flags and the status are not compared.
structure MachineState.SameExcept (t s : MachineState) (c : Changes) : Prop where
  sameRegisters : c.unrestricted = false → ∀ register, register ∉ c.registers → t.registers register = s.registers register
  sameXmm : c.unrestricted = false → ∀ register, register ∉ c.xmm → t.xmmRegisters register = s.xmmRegisters register
  sameMemory : c.unrestricted = false → ∀ address, (∀ r ∈ c.memory, ¬ r.Contains address) →
    t.memory address = s.memory address
  sameKernel : c.unrestricted = false → c.kernel = false → t.kernel = s.kernel
  sameFiles : c.unrestricted = false → c.files = false → t.files = s.files
  sameCode : t.code = s.code

theorem MachineState.SameExcept.trans {s u t : MachineState} {c : Changes}
    (last : t.SameExcept u c) (first : u.SameExcept s c) : t.SameExcept s c :=
  ⟨fun l r h => (last.sameRegisters l r h).trans (first.sameRegisters l r h),
   fun l x h => (last.sameXmm l x h).trans (first.sameXmm l x h),
   fun l p h => (last.sameMemory l p h).trans (first.sameMemory l p h),
   fun l k => (last.sameKernel l k).trans (first.sameKernel l k),
   fun l f => (last.sameFiles l f).trans (first.sameFiles l f),
   last.sameCode.trans first.sameCode⟩

-- Laws Rivet's tactics build proofs with. Proofs never name them.
namespace Internal

theorem MachineState.SameExcept.refl {s : MachineState} {c : Changes} : s.SameExcept s c :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem MachineState.SameExcept.all {t s : MachineState} {c : Changes} (sameCode : t.code = s.code)
    (all : c.unrestricted = true := by rfl) : t.SameExcept s c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, sameCode⟩ <;> intro limited <;> simp [all] at limited

-- The vector registers outside `c`, kept from `s` to `t`: by a step that wrote none, and by a nested
-- block whose change lists only vector registers `c` lists.
def Changes.SameXmm (c : Changes) (t s : MachineState) : Prop :=
  ∀ register, register ∉ c.xmm → t.xmmRegisters register = s.xmmRegisters register

namespace Changes.SameXmm

theorem refl {c : Changes} {s : MachineState} : Changes.SameXmm c s s := fun _ _ => rfl

theorem of_eq {c : Changes} {t u s : MachineState} (same : t.xmmRegisters = u.xmmRegisters)
    (rest : Changes.SameXmm c u s) : Changes.SameXmm c t s :=
  fun register out => same ▸ rest register out

theorem nested {c inner : Changes} {t u s : MachineState} (kept : t.SameExcept u inner)
    (limited : inner.unrestricted = false) (within : ∀ register ∈ inner.xmm, register ∈ c.xmm) (rest : Changes.SameXmm c u s) : Changes.SameXmm c t s :=
  fun register out => (kept.sameXmm limited register fun listed => out (within register listed)).trans (rest register out)

end Changes.SameXmm

end Internal

end Rivet
