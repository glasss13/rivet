module
public import Rivet
@[expose] public section
namespace ThreadPointer
open Rivet

def install := Code.ofBytes 0x1000 [
    0xb8,158,0,0,0,
    0xbf,2,16,0,0,
    0x0f,0x05,
    0x48,0xff,0xc0,
    0x64,0x48,0x8b,0x14,0x25,0,0,0,0]

theorem threadPointer (tls : Region) : Block (install.at 0x1000) {
    requires s := s.kernel.passes .arch_prctl ∧ (s.registers .rsi).toNat < X86.User.taskSize ∧
      s.kernel.Readable tls ∧ tls.Has (s.registers .rsi) 8 ∧ (s.registers .rsi).toNat % 8 = 0
    changes _ _ := {registers := [.rax,.rdx,.rcx,.rdi,.r11,.fsBase]}
    ensures s t := t.status = .running 0x1018 ∧ t.registers .fsBase = s.registers .rsi ∧
      t.registers .rax = 1#64 ∧ t.registers .rdx = readLittleEndian s.memory (s.registers .rsi) 8 } := by
  intro s entry pre
  obtain ⟨maySet,low,readable,inside,aligned⟩ := pre
  rivet_step to 0x1018
  exact Block.done

end ThreadPointer
