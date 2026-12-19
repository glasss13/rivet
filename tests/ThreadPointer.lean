module
import Rivet
open Rivet

def install := Code.ofBytes 0x1000 [
    0xb8,158,0,0,0,
    0xbf,2,16,0,0,
    0x0f,0x05,
    0x48,0xff,0xc0]

theorem threadPointer : Block (install.at 0x1000) {
    requires s := s.kernel.passes .arch_prctl ∧ (s.registers .rsi).toNat < X86.User.taskSize
    changes _ _ := {registers := [.rax,.rcx,.rdi,.r11,.fsBase]}
    ensures s t := t.status = .running 0x100f ∧ t.registers .fsBase = s.registers .rsi ∧
      t.registers .rax = 1#64 } := by
  intro s entry pre
  obtain ⟨maySet,low⟩ := pre
  rivet_step to 0x100f
  exact Block.done
