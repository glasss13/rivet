module
public import Rivet
@[expose] public section
namespace Call
open Rivet

def code := Code.ofBytes 0x5000 [0xe8,2,0,0,0,0xeb,4,0x48,0xff,0xc0,0xc3]

theorem callRoundtrip (stack : Region) : Block (code.at 0x5000) {
    requires s := s.kernel.Writable stack ∧ stack.Has (s.registers .rsp - 8#64) 8 ∧
      (s.registers .rsp - 8#64).toNat % 8 = 0
    changes _ _ := {registers := [.rax,.rsp],memory := [stack]}
    ensures s t := t.status = .running 0x500b ∧ t.registers .rsp = s.registers .rsp ∧
      t.registers .rax = s.registers .rax + 1#64 } := by
  intro s entry pre
  rivet_step to 0x500b
  exact Block.done

end Call
