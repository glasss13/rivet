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

example : increment.at inc 0x1000 0x1003 := by rivet_verify
example : increment.at add 0x2000 0x2004 := by rivet_verify
example : keepCarry.at inc 0x1000 0x1003 := by rivet_verify

example : True := by
  fail_if_success have : keepCarry.at add 0x2000 0x2004 := by rivet_verify
  fail_if_success have : ({ increment with changes := fun _ _ => {} } : Effect).at inc 0x1000 0x1003 := by rivet_verify
  trivial

def down := Code.ofBytes 0x3000 [0x48, 0xff, 0xc9, 0x75, 0xfb]

abbrev decrement : Effect where
  changes _ _ := { registers := [.rcx] }
  ensures s t := t.registers .rcx = s.registers .rcx - 1#64

theorem pass : decrement.branch down 0x3000 0x3005 (fun s => s.registers .rcx - 1#64 = 0#64) := by
  rivet_verify branch 0x3003

abbrev countdown : Effect where
  requires s := s.registers .rcx ≠ 0#64
  changes _ _ := { registers := [.rcx] }
  ensures _ t := t.status = .running 0x3005 ∧ t.registers .rcx = 0#64

example (s : MachineState) (loaded : s.Holds down) (entry : s.status = .running 0x3000) :
    Rivet.Block s countdown := by
  intro positive
  refine .loop (fun t => t.status = .running 0x3000 ∧ t.registers .rcx ≠ 0#64)
    (fun t => (t.registers .rcx).toNat) ⟨entry, positive⟩ ?_
  intro t kept inv
  rivet_call pass
  · exact .done (.inl ⟨⟨by rivet_known, by rivet_known⟩, by rivet_arith [inv.2]⟩)
  · exact Block.done (.inr ⟨by rivet_known, by rivet_known⟩)

def push := Code.ofBytes 0x4000 [0x53]

abbrev save (stack : Region) : Effect where
  requires s := s.kernel.Writes stack ∧ stack.Has (s.registers .rsp - 8#64) 8
  changes s h := { registers := [.rsp], memory := [stack.at (s.registers .rsp - 8#64) 8 h.2] }
  ensures s t := t.registers .rsp = s.registers .rsp - 8#64 ∧
    readBytes t.memory (t.registers .rsp) 8 = s.registers .rbx

theorem saved (stack : Region) : (save stack).at push 0x4000 0x4001 := by rivet_verify step

example (stack : Region) : (save stack).from push 0x4000 := by
  intro s loaded entry pre
  rivet_call saved stack (pre := pre)
  exact Block.done

example (stack : Region) (s : MachineState) (_loaded : s.Holds push) (_entry : s.status = .running 0x4000)
    (_writes : s.kernel.Writes stack) : Block s {} (fun t => t = s) := by
  fail_if_success rivet_call saved stack
  exact Block.done rfl

example (s : MachineState) (h : Block s {} (fun t => t = s)) : Block s {} (fun t => t = s) :=
  h.then fun _ kept post => .done post kept

end Effects
