-- Run with `lake env lean tests/Spelling.lean`.
module
import Rivet
open Rivet

-- Check the actual normal forms. Definitional equality alone can hide a missed reduction.
local macro "check_literal " e:term " => " expected:term : command =>
  `(example : $e = $expected := by
      conv =>
        lhs
        simp only [rivet]
        guard_target =ₛ $expected)

check_literal (127#8).saddOverflow 1#8 => true
check_literal (128#8).ssubOverflow 1#8 => true
check_literal (19#32).ssubOverflow 8#32 => false
check_literal (0#64).saddOverflow 1#64 => false

check_literal (0#64).ctz => 64#64
check_literal (0#64).clz => 64#64
check_literal (8#32).ctz => 3#32
check_literal (8#32).clz => 28#32
check_literal (1#64).rotateRight 65 => 0x8000000000000000#64
check_literal (1#64).rotateLeft 64 => 1#64
check_literal (0x81#8).rotateLeft 1 => 3#8
check_literal (255#8).signExtend 64 => 0xffffffffffffffff#64
check_literal (128#8).getLsbD (min 9 7) => true
check_literal (1#8).getMsbD 7 => true
check_literal (1#8).getLsbD 8 => false
check_literal (1#8).getMsbD 8 => false

check_literal (1#16 == 2#16) => false
check_literal (1#16 != 2#16) => true
check_literal ((3 : Int) - 4 == -1) => true
check_literal ((-2 : Int) * 3 != 6) => true
check_literal (true && false) => false
check_literal (false || true) => true
check_literal (true != false) => true
check_literal (false == true) => false
check_literal (!true) => false

example (x y : BitVec 32) :
    ((x - y).msb = x.ssubOverflow y) ↔ y.toInt ≤ x.toInt := by
  simp only [rivet]

example (x : BitVec 32) (i : Nat) (h : x.ssubOverflow 1#32 = x.getLsbD i) :
    x.ssubOverflow 1#32 = x.getLsbD i := by
  fail_if_success simp only [rivet]
  exact h

-- cmp eax, 8; jo +2. A concrete overflow flag lets the stepper take the fallthrough.
example (s : MachineState) (loaded : s.Holds (Code.ofBytes 0x1000 [0x83, 0xf8, 8, 0x70, 2]))
    (entry : s.status = .running 0x1000) (ax : s.registers .rax = 19) :
    Block s {} (fun t => t.status = .running 0x1005) := by
  rivet_step to 0x1005
  exact Block.done
