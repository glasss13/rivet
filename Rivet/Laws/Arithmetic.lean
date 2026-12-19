module
public import Rivet.Laws.SimpSet
public section
namespace Rivet.Internal

section Simplifications

attribute [rivet_arith_simp] BitVec.msb_eq_decide

end Simplifications

section Transformations

-- Expose bounded offsets to `lia` without modular arithmetic.
@[lia =] theorem toNat_ofNat_of_lt {w n : Nat} (small : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

end Transformations

end Rivet.Internal
