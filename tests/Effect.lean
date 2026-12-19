module
import Rivet
open Rivet

namespace Effects

def inc := Code.ofBytes 0x1000 [0x48, 0xff, 0xc0]
def add := Code.ofBytes 0x2000 [0x48, 0x83, 0xc0, 1]

abbrev increment : Effect where
  changes _ _ := { registers := [.rax] }
  ensures s t := t.registers .rax = s.registers .rax + 1#64

abbrev keepCarry : Effect :=
  { increment with ensures := fun s t => increment.ensures s t ∧ t.carryFlag = s.carryFlag }

example : Block (inc.at 0x1000) (increment.endingAt 0x1003) := by
  intro s entry pre
  rivet_step
  exact Block.done

example : Block (add.at 0x2000) (increment.endingAt 0x2004) := by
  intro s entry pre
  rivet_step
  exact Block.done

example : Block (inc.at 0x1000) (keepCarry.endingAt 0x1003) := by
  intro s entry pre
  rivet_step
  exact Block.done

example : True := by
  fail_if_success
    have : Block (add.at 0x2000) (keepCarry.endingAt 0x2004) := by
      intro s entry pre
      rivet_step
      exact Block.done
  fail_if_success
    have : Block (inc.at 0x1000) (({ increment with changes := fun _ _ => {} } : Effect).endingAt 0x1003) := by
      intro s entry pre
      rivet_step
      exact Block.done
  trivial

def down := Code.ofBytes 0x3000 [0x48, 0xff, 0xc9, 0x75, 0xfb]

abbrev decrement : Effect where
  changes _ _ := { registers := [.rcx] }
  ensures s t := t.registers .rcx = s.registers .rcx - 1#64

abbrev onePass (head exit : BitVec 64) : Effect :=
  { decrement with ensures := fun s t =>
      (s.registers .rcx - 1#64 ≠ 0#64 ∧ (decrement.endingAt head).ensures s t) ∨
      (s.registers .rcx - 1#64 = 0#64 ∧ (decrement.endingAt exit).ensures s t) }

theorem pass : Block (down.at 0x3000) (onePass 0x3000 0x3005) := by
  intro s start pre
  rivet_step
  rivet_step if more
  · exact Block.done (.inl (by rivet_known))
  · exact Block.done (.inr (by rivet_known))

abbrev countdown : Effect where
  requires s := s.registers .rcx ≠ 0#64
  changes _ _ := { registers := [.rcx] }
  ensures _ t := t.registers .rcx = 0#64

example : Block (down.at 0x3000) (countdown.endingAt 0x3005) := by
  intro s entry positive
  refine Block.loop (fun t => t.status = .running 0x3000 ∧ t.registers .rcx ≠ 0#64)
    (fun t => (t.registers .rcx).toNat) (initial := ⟨entry.2, positive⟩) (body := ?_)
  intro t kept inv
  rivet_call pass as u
  · exact Block.done (.inl ⟨⟨by rivet_known, by rivet_known⟩, by rivet_arith [inv.2]⟩)
  · exact Block.done (post := .inr ⟨by rivet_known, by rivet_known⟩) (kept := u_kept.trans kept)

def push := Code.ofBytes 0x4000 [0x53]

abbrev save (stack : Region) : Effect where
  requires s := s.kernel.Writable stack ∧ stack.Has (s.registers .rsp - 8#64) 8 ∧ (s.registers .rsp - 8#64).toNat % 8 = 0
  changes s h := { registers := [.rsp], memory := [stack.at (s.registers .rsp - 8#64) 8 h.2.1] }
  ensures s t := t.registers .rsp = s.registers .rsp - 8#64 ∧
    readLittleEndian t.memory (t.registers .rsp) 8 = s.registers .rbx

theorem saved (stack : Region) : Block (push.at 0x4000) ((save stack).endingAt 0x4001) := by
  intro s entry pre
  rivet_step
  exact Block.done

example (stack : Region) : Block (push.at 0x4000) (save stack) := by
  intro s entry pre
  rivet_call saved stack (entry := entry) (pre := pre)
  exact Block.done

abbrev unchanged : Effect where
  changes _ _ := {}
  ensures s t := t = s

example (stack : Region) : Block (fun s => push.at 0x4000 s ∧ s.kernel.Writable stack) unchanged := by
  intro s entry pre
  fail_if_success rivet_call saved stack
  exact Block.done rfl

end Effects
