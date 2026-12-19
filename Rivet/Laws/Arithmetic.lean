module
public import Rivet.Laws.SimpSet
public section
namespace Rivet.Internal

section Simplifications

attribute [rivet_arith_simp] BitVec.msb_eq_decide

end Simplifications

section Transformations

attribute [lia =] BitVec.toNat_ofFin BitVec.toInt_eq_toNat_of_lt

@[lia =] theorem toNat_ofNat_of_lt {w n : Nat} (small : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

@[lia =] theorem signExtend_eq_setWidth_of_lt {w v : Nat} {x : BitVec w} (small : 2 * x.toNat < 2^w) :
    x.signExtend v = x.setWidth v :=
  BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr small)

@[lia =] theorem clearByte (r : BitVec 64) (small : r.toNat < 256) :
    r &&& 0xffffffffffffff00#64 = 0#64 := by
  lia

end Transformations

end Rivet.Internal
