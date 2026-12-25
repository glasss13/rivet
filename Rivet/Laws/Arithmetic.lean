module
public import Rivet.Laws.SimpSet
public section
namespace Rivet.Internal

section Simplifications

attribute [rivet_arith_simp] BitVec.msb_eq_decide BitVec.not_eq_neg_add BitVec.saddOverflow BitVec.ssubOverflow
  BitVec.getLsbD Nat.testBit_eq_decide_div_mod_eq

@[rivet_arith_simp] theorem signExtend_eq_add (value : BitVec w) (positive : 0 < w) (wider : w ≤ v) :
    value.signExtend v = value.setWidth v +
      if value < BitVec.ofNat w (2 ^ (w - 1)) then 0 else BitVec.ofNat v (2 ^ v - 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  have half : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have below : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) wider
  have small := value.isLt
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : value.toNat < 2 ^ v)]
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt half]
  by_cases high : 2 ^ (w - 1) ≤ value.toNat
  · simp only [high, Nat.not_lt.mpr high, decide_true, ite_true, ite_false, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ v - 2 ^ w < 2 ^ v)]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp [high, Nat.lt_of_not_le high, Nat.mod_eq_of_lt (by omega : value.toNat < 2 ^ v)]

end Simplifications

section Transformations

attribute [lia =] BitVec.toNat_ofFin BitVec.toInt_eq_toNat_of_lt

@[lia =] theorem toNat_ofNat_of_lt {w n : Nat} (small : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

@[lia =] theorem toInt_of_negative {w : Nat} {x : BitVec w} (high : 2^w ≤ 2 * x.toNat) :
    x.toInt = x.toNat - (2^w : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_right_of_eq_false]; simpa using high

@[lia =] theorem clearByte (r : BitVec 64) (small : r.toNat < 256) :
    r &&& 0xffffffffffffff00#64 = 0#64 := by
  lia

end Transformations

end Rivet.Internal
