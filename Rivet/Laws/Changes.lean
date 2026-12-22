module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.Code
public import Rivet.Laws.Memory
@[expose] public section
namespace Rivet

structure Changes where
  registers : List Reg := []
  xmm : List Xmm := []
  memory : List Region := []
  /-- `none` preserves the kernel. `some regions` may map new memory and may unmap or
  reprotect existing memory only in `regions`. -/
  kernel : Option (List Region) := none
  files : Bool := false
  unrestricted : Bool := false

def Changes.remapped (c : Changes) : List Region := c.kernel.getD []

def Changes.KeepsMapping (c : Changes) (start : Kernel) (address : BitVec 64) : Prop :=
  (c.kernel.isSome = true → (start.access address).mapped = true) ∧ ∀ r ∈ c.remapped, ¬ r.Contains address

def Changes.Untouched (c : Changes) (start : Kernel) (address : BitVec 64) : Prop :=
  c.KeepsMapping start address ∧ ∀ r ∈ c.memory, ¬ r.Contains address

abbrev Changes.all : Changes := { unrestricted := true }

-- Clip the frame at the address limit. Permissions still cover the full requested length.
def Internal.Region.written (p : BitVec 64) (n : Nat) : Region :=
  Internal.Region.root p (min n (2^64 - p.toNat)) (by have := p.isLt; omega)

def Operand.changes (operand : Operand) (state : MachineState) : Changes :=
  match operand with
  | .reg8 register | .reg16 register | .reg32 register => { registers := [register.parent] }
  | .reg64 register => { registers := [register] }
  | .memory width address =>
    { memory := [Internal.Region.written (address.evaluate state.registers) width.bytes] }
  | .immediate _ => {}

syntax (name := Internal.rivetKnown) "rivet_known" : tactic

-- Even Changes.all preserves code. Flags and status are outside the frame.
structure MachineState.SameExcept (t s : MachineState) (c : Changes) : Prop where
  sameRegisters : c.unrestricted = false → ∀ register, register ∉ c.registers → t.registers register = s.registers register
  sameXmm : c.unrestricted = false → ∀ register, register ∉ c.xmm → t.xmmRegisters register = s.xmmRegisters register
  sameMemory : c.unrestricted = false → ∀ address, c.Untouched s.kernel address →
    t.memory address = s.memory address
  sameAccess : c.unrestricted = false → ∀ address, c.KeepsMapping s.kernel address →
    t.kernel.access address = s.kernel.access address
  sameKernel : c.unrestricted = false → c.kernel = none → t.kernel = s.kernel
  sameFiles : c.unrestricted = false → c.files = false → t.files = s.files
  sameCode : t.code = s.code

theorem MachineState.SameExcept.trans {s u t : MachineState} {c : Changes}
    (last : t.SameExcept u c) (first : u.SameExcept s c) : t.SameExcept s c :=
  ⟨fun l r h => (last.sameRegisters l r h).trans (first.sameRegisters l r h),
   fun l x h => (last.sameXmm l x h).trans (first.sameXmm l x h),
   fun l p h => (last.sameMemory l p ⟨⟨first.sameAccess l p h.1 ▸ h.1.1, h.1.2⟩, h.2⟩).trans (first.sameMemory l p h),
   fun l p m => (last.sameAccess l p ⟨first.sameAccess l p m ▸ m.1, m.2⟩).trans (first.sameAccess l p m),
   fun l k => (last.sameKernel l k).trans (first.sameKernel l k),
   fun l f => (last.sameFiles l f).trans (first.sameFiles l f),
   last.sameCode.trans first.sameCode⟩

namespace Internal

theorem MachineState.SameExcept.refl {s : MachineState} {c : Changes} : s.SameExcept s c :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem MachineState.SameExcept.all {t s : MachineState} {c : Changes} (sameCode : t.code = s.code)
    (all : c.unrestricted = true := by rfl) : t.SameExcept s c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sameCode⟩ <;> intro limited <;> simp [all] at limited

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
