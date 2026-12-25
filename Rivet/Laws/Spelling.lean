module
public import Rivet.Laws.SimpSet
public meta import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public meta import Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec
public meta import Lean.Meta.CtorRecognizer
public meta import Lean.Meta.Sym.LitValues
@[expose] public section
namespace Rivet.Internal

section Identities

attribute [rivet] Nat.add_zero Nat.mul_one
attribute [rivet] BitVec.setWidth_setWidth_of_le BitVec.setWidth_eq BitVec.setWidth_zero
  BitVec.extractLsb'_eq_self BitVec.ushiftRight_zero BitVec.shiftLeft_zero
  BitVec.xor_self BitVec.and_self BitVec.sub_self BitVec.sub_zero
  BitVec.zero_add BitVec.add_zero BitVec.one_mul BitVec.mul_one
  BitVec.zero_or

attribute [rivet] and_self or_false false_or or_true true_or and_true true_and and_false false_and
  not_true_eq_false not_false_eq_true eq_self true_implies false_implies Classical.not_not
  Bool.false_eq_true Bool.true_eq_false Bool.not_true Bool.not_false
  Bool.not_eq_true' Bool.and_eq_true Bool.or_eq_true Bool.and_true
  Bool.or_false Bool.false_or Bool.false_and decide_true decide_false
  decide_eq_true_eq decide_eq_false_iff_not beq_iff_eq beq_eq_false_iff_ne ne_eq

attribute [rivet] List.all_nil List.all_cons List.map_nil List.map_cons List.sum_nil List.sum_cons

-- Unfolding constructor arguments can recurse through large arithmetic expressions.
simproc [rivet] distinctConstructors (_ = _) := fun e => do
  let_expr Eq _ lhs rhs := e | return .continue
  let some left ← Lean.Meta.isConstructorApp? lhs | return .continue
  let some right ← Lean.Meta.isConstructorApp? rhs | return .continue
  if left.name == right.name then return .continue
  reduceCtorEq e
simproc ↓ [rivet] decidedIte (ite _ _ _) := reduceIte

end Identities

section LiteralEvaluation

dsimproc [rivet] natAdd ((_ + _ : Nat)) := Nat.reduceAdd
dsimproc [rivet] natSub ((_ - _ : Nat)) := Nat.reduceSub
dsimproc [rivet] natMul ((_ * _ : Nat)) := Nat.reduceMul
dsimproc [rivet] natDiv ((_ / _ : Nat)) := Nat.reduceDiv
dsimproc [rivet] natMod ((_ % _ : Nat)) := Nat.reduceMod
dsimproc [rivet] natPow ((_ ^ _ : Nat)) := Nat.reducePow
dsimproc [rivet] natMin (min (_ : Nat) _) := fun e => do
  let_expr Min.min _ _ x y := e | return .continue
  let (some x, some y) := (← Lean.Meta.getNatValue? x, ← Lean.Meta.getNatValue? y) | return .continue
  return .done (Lean.toExpr (min x y))
simproc [rivet] natLt ((_ : Nat) < _) := Nat.reduceLT
simproc [rivet] natLe ((_ : Nat) ≤ _) := fun e => do
  let_expr LE.le _ _ x y := e | return .continue
  let (some x, some y) := (← Lean.Meta.getNatValue? x, ← Lean.Meta.getNatValue? y) | return .continue
  Lean.Meta.Simp.evalPropStep e (x ≤ y)
simproc [rivet] natEq ((_ : Nat) = _) := fun e => do
  let_expr Eq _ x y := e | return .continue
  let (some x, some y) := (← Lean.Meta.getNatValue? x, ← Lean.Meta.getNatValue? y) | return .continue
  Lean.Meta.Simp.evalPropStep e (x = y)

attribute [rivet] Int.cast_ofNat_Int
dsimproc [rivet] intAdd ((_ + _ : Int)) := Int.reduceAdd
dsimproc [rivet] intSub ((_ - _ : Int)) := Int.reduceSub
dsimproc [rivet] intMul ((_ * _ : Int)) := Int.reduceMul
dsimproc [rivet] intTDiv (Int.tdiv _ _) := Int.reduceTDiv
dsimproc [rivet] intTMod (Int.tmod _ _) := Int.reduceTMod
dsimproc [rivet] intBEq ((_ : Int) == _) := Int.reduceBEq
dsimproc [rivet] intBNe ((_ : Int) != _) := Int.reduceBNe
dsimproc [rivet] intPow ((_ ^ _ : Int)) := Int.reducePow
dsimproc [rivet] intToNat (Int.toNat _) := Int.reduceToNat
simproc [rivet] intLe ((_ : Int) ≤ _) := Int.reduceLE
simproc [rivet] intLt ((_ : Int) < _) := Int.reduceLT

attribute [rivet] BitVec.ofNat_eq_ofNat
dsimproc [rivet] wordOfNat (BitVec.ofNat _ _) := BitVec.reduceOfNat
dsimproc [rivet] wordAdd ((_ + _ : BitVec _)) := BitVec.reduceAdd
dsimproc [rivet] wordSub ((_ - _ : BitVec _)) := BitVec.reduceSub
dsimproc [rivet] wordMul ((_ * _ : BitVec _)) := BitVec.reduceMul
dsimproc [rivet] wordAnd ((_ &&& _ : BitVec _)) := BitVec.reduceAnd
dsimproc [rivet] wordOr ((_ ||| _ : BitVec _)) := BitVec.reduceOr
dsimproc [rivet] wordXor ((_ ^^^ _ : BitVec _)) := BitVec.reduceXOr
dsimproc [rivet] wordNot ((~~~ _ : BitVec _)) := BitVec.reduceNot
dsimproc [rivet] wordNeg ((- _ : BitVec _)) := BitVec.reduceNeg
dsimproc [rivet] wordShiftLeft ((_ <<< _ : BitVec _)) := BitVec.reduceHShiftLeft
dsimproc [rivet] wordShiftLeft' ((_ <<< _ : BitVec _)) := BitVec.reduceHShiftLeft'
dsimproc [rivet] wordShiftRight ((_ >>> _ : BitVec _)) := BitVec.reduceHShiftRight
dsimproc [rivet] wordShiftRight' ((_ >>> _ : BitVec _)) := BitVec.reduceHShiftRight'
dsimproc [rivet] wordSshiftRight (BitVec.sshiftRight _ _) := BitVec.reduceSShiftRight
dsimproc [rivet] wordRotateLeft (BitVec.rotateLeft _ _) := BitVec.reduceRotateLeft
dsimproc [rivet] wordRotateRight (BitVec.rotateRight _ _) := BitVec.reduceRotateRight
dsimproc [rivet] wordGetLsb (BitVec.getLsbD _ _) := BitVec.reduceGetLsb
dsimproc [rivet] wordGetMsb (BitVec.getMsbD _ _) := BitVec.reduceGetMsb
dsimproc [rivet] wordClz (BitVec.clz _) := BitVec.reduceClz
dsimproc [rivet] wordCtz (BitVec.ctz _) := fun e => do
  let_expr BitVec.ctz _ v := e | return .continue
  let some ⟨_, value⟩ ← Lean.Meta.getBitVecValue? v | return .continue
  return .done (Lean.toExpr value.ctz)
dsimproc [rivet] wordExtract (BitVec.extractLsb' _ _ _) := BitVec.reduceExtractLsb'
dsimproc [rivet] wordAppend ((_ ++ _ : BitVec _)) := BitVec.reduceAppend
dsimproc [rivet] wordSetWidth (BitVec.setWidth _ _) := BitVec.reduceSetWidth
dsimproc [rivet] wordSignExtend (BitVec.signExtend _ _) := BitVec.reduceSignExtend
dsimproc [rivet] wordBEq ((_ : BitVec _) == _) := BitVec.reduceBEq
dsimproc [rivet] wordBNe ((_ : BitVec _) != _) := BitVec.reduceBNe
simproc [rivet] wordEq ((_ : BitVec _) = _) := BitVec.reduceEq
simproc [rivet] wordLt ((_ : BitVec _) < _) := BitVec.reduceLT
simproc [rivet] wordLe ((_ : BitVec _) ≤ _) := BitVec.reduceLE
dsimproc [rivet] wordToNat (BitVec.toNat _) := BitVec.reduceToNat
dsimproc [rivet] wordToInt (BitVec.toInt _) := BitVec.reduceToInt
dsimproc [rivet] wordMsb (BitVec.msb _) := fun e => do
  let_expr BitVec.msb _ v := e | return .continue
  let some ⟨_, value⟩ ← Lean.Meta.getBitVecValue? v | return .continue
  return .done (Lean.toExpr value.msb)

private meta def wordOverflow (op : {w : Nat} → BitVec w → BitVec w → Bool) :
    Lean.Meta.Simp.DSimproc := fun e => do
  let some ⟨w, x⟩ ← Lean.Meta.getBitVecValue? e.appFn!.appArg! | return .continue
  let some ⟨v, y⟩ ← Lean.Meta.getBitVecValue? e.appArg! | return .continue
  if h : v = w then return .done (Lean.toExpr (op x (h ▸ y)))
  return .continue

dsimproc [rivet] wordSaddOverflow (BitVec.saddOverflow _ _) := wordOverflow BitVec.saddOverflow
dsimproc [rivet] wordSsubOverflow (BitVec.ssubOverflow _ _) := wordOverflow BitVec.ssubOverflow

private meta def boolBin (op : Bool → Bool → Bool) : Lean.Meta.Simp.DSimproc := fun e => do
  let some x := (Lean.Meta.Sym.getBoolValue? e.appFn!.appArg!).run | return .continue
  let some y := (Lean.Meta.Sym.getBoolValue? e.appArg!).run | return .continue
  return .done (Lean.toExpr (op x y))

dsimproc [rivet] boolAnd (_ && _) := boolBin Bool.and
dsimproc [rivet] boolOr (_ || _) := boolBin Bool.or
dsimproc [rivet] boolBEq ((_ : Bool) == _) := boolBin (· == ·)
dsimproc [rivet] boolBNe ((_ : Bool) != _) := boolBin (· != ·)

end LiteralEvaluation

section Displacements

-- Rewrite negative displacements as subtraction before wordNeg folds the literal.
attribute [rivet] BitVec.ofInt_ofNat BitVec.ofInt_neg BitVec.add_neg_eq_sub

@[rivet ↓] theorem add_ofInt_neg (x : BitVec w) (n : Int) :
    x + BitVec.ofInt w (-n) = x - BitVec.ofInt w n := by
  rw [BitVec.ofInt_neg, BitVec.add_neg_eq_sub]
@[rivet ↓] theorem add_ofInt_negSucc (x : BitVec w) (n : Nat) :
    x + BitVec.ofInt w (Int.negSucc n) = x - BitVec.ofNat w (n + 1) := by
  rw [← Int.neg_ofNat_succ, BitVec.ofInt_neg, BitVec.add_neg_eq_sub, BitVec.ofInt_natCast]
@[rivet ↓] theorem sub_ofInt_neg (x : BitVec w) (n : Int) :
    x - BitVec.ofInt w (-n) = x + BitVec.ofInt w n := by
  rw [BitVec.ofInt_neg, BitVec.sub_eq_add_neg, BitVec.neg_neg]
@[rivet ↓] theorem sub_ofInt_negSucc (x : BitVec w) (n : Nat) :
    x - BitVec.ofInt w (Int.negSucc n) = x + BitVec.ofNat w (n + 1) := by
  rw [← Int.neg_ofNat_succ, BitVec.ofInt_neg, BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.ofInt_natCast]
@[rivet ↓] theorem add_neg_sub (x y : BitVec w) : x + -y = x - y :=
  BitVec.add_neg_eq_sub

@[rivet] theorem sub_ofNat_sub_ofNat (x : BitVec w) (a b : Nat) :
    x - BitVec.ofNat w a - BitVec.ofNat w b = x - BitVec.ofNat w (a + b) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat]
@[rivet] theorem add_ofNat_add_ofNat (x : BitVec w) (a b : Nat) :
    x + BitVec.ofNat w a + BitVec.ofNat w b = x + BitVec.ofNat w (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
@[rivet] theorem add_ofNat_sub_ofNat_of_le (x : BitVec w) {a b : Nat} (le : b ≤ a) :
    x + BitVec.ofNat w a - BitVec.ofNat w b = x + BitVec.ofNat w (a - b) := by
  rw [← Nat.sub_add_cancel le, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.add_sub_cancel,
    Nat.add_sub_cancel]
@[rivet] theorem add_ofNat_sub_ofNat_of_ge (x : BitVec w) {a b : Nat} (ge : a ≤ b) :
    x + BitVec.ofNat w a - BitVec.ofNat w b = x - BitVec.ofNat w (b - a) := by
  rw [← Nat.sub_add_cancel ge, ← BitVec.ofNat_add_ofNat, Nat.add_sub_cancel]
  grind
@[rivet] theorem sub_ofNat_add_ofNat_of_le (x : BitVec w) {a b : Nat} (le : b ≤ a) :
    x - BitVec.ofNat w a + BitVec.ofNat w b = x - BitVec.ofNat w (a - b) := by
  rw [← Nat.sub_add_cancel le, ← BitVec.ofNat_add_ofNat, Nat.add_sub_cancel]
  grind
@[rivet] theorem sub_ofNat_add_ofNat_of_ge (x : BitVec w) {a b : Nat} (ge : a ≤ b) :
    x - BitVec.ofNat w a + BitVec.ofNat w b = x + BitVec.ofNat w (b - a) := by
  rw [← Nat.sub_add_cancel ge, ← BitVec.ofNat_add_ofNat, Nat.add_sub_cancel]
  grind

end Displacements

section Comparisons

attribute [rivet] BitVec.lt_irrefl BitVec.not_lt BitVec.not_le

@[rivet] theorem le_and_ne_iff_lt {a b : BitVec w} : (b ≤ a ∧ ¬a = b) ↔ b < a := by
  bv_omega
@[rivet] theorem lt_or_eq_iff_le {a b : BitVec w} : (a < b ∨ a = b) ↔ a ≤ b := by
  bv_omega

@[rivet] theorem sub_eq_zero_iff (x y : BitVec w) : x - y = 0#w ↔ x = y := by
  simp [BitVec.sub_eq_iff_eq_add]

-- After CMP, SF = OF means signed y ≤ x.
attribute [rivet] bne_iff_ne Int.not_lt Int.not_le

@[rivet] theorem msb_sub_eq_ssubOverflow_iff (x y : BitVec w) :
    ((x - y).msb = x.ssubOverflow y) ↔ y.toInt ≤ x.toInt := by
  rcases w with _ | w
  · simp [BitVec.of_length_zero, BitVec.ssubOverflow]
  have below := @BitVec.toInt_sub_toInt_lt_twoPow_iff (w + 1) x y
  have above := @BitVec.twoPow_le_toInt_sub_toInt_iff (w + 1) x y
  have inside (low : -(2 : Int) ^ w ≤ x.toInt - y.toInt) (high : x.toInt - y.toInt < 2 ^ w) :
      (x - y).toInt = x.toInt - y.toInt := by
    rw [BitVec.toInt_sub]
    apply Int.bmod_eq_of_le_mul_two <;> push_cast [Nat.pow_succ] <;> omega
  rw [← BitVec.toInt_sub, Nat.add_one_sub_one] at below above
  rw [BitVec.msb_eq_toInt, BitVec.ssubOverflow, Nat.add_one_sub_one]
  by_cases low : -(2 : Int) ^ w ≤ x.toInt - y.toInt <;> by_cases high : x.toInt - y.toInt < 2 ^ w
  all_goals rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true]
  · rw [inside low high]; omega
  all_goals omega
@[rivet] theorem ssubOverflow_self (x : BitVec w) : x.ssubOverflow x = false := by
  simp [BitVec.ssubOverflow, Int.pow_pos, Int.le_of_lt]
@[rivet] theorem msb_eq_ssubOverflow_zero_iff (x : BitVec w) :
    (x.msb = x.ssubOverflow 0#w) ↔ 0 ≤ x.toInt := by
  simpa using msb_sub_eq_ssubOverflow_iff x 0

@[rivet] theorem toInt_lt_or_eq_iff_le {x y : BitVec w} : (x.toInt < y.toInt ∨ x = y) ↔ x.toInt ≤ y.toInt := by
  rw [← BitVec.toInt_inj]; omega
@[rivet] theorem toInt_le_and_ne_iff_lt {x y : BitVec w} : (y.toInt ≤ x.toInt ∧ ¬x = y) ↔ y.toInt < x.toInt := by
  rw [← BitVec.toInt_inj]; omega
@[rivet] theorem toInt_lt_or_eq_iff_le_right {x y : BitVec w} {c : Int} (value : y.toInt = c) :
    (x.toInt < c ∨ x = y) ↔ x.toInt ≤ c := by
  subst value; exact toInt_lt_or_eq_iff_le
@[rivet] theorem toInt_lt_or_eq_iff_le_left {x y : BitVec w} {c : Int} (value : x.toInt = c) :
    (c < y.toInt ∨ x = y) ↔ c ≤ y.toInt := by
  subst value; exact toInt_lt_or_eq_iff_le
@[rivet] theorem toInt_le_and_ne_iff_lt_right {x y : BitVec w} {c : Int} (value : y.toInt = c) :
    (c ≤ x.toInt ∧ ¬x = y) ↔ c < x.toInt := by
  subst value; exact toInt_le_and_ne_iff_lt
@[rivet] theorem toInt_le_and_ne_iff_lt_left {x y : BitVec w} {c : Int} (value : x.toInt = c) :
    (y.toInt ≤ c ∧ ¬x = y) ↔ y.toInt < c := by
  subst value; exact toInt_le_and_ne_iff_lt

end Comparisons

section PartialRegisters

attribute [rivet] BitVec.signExtend_eq_setWidth_of_le
@[rivet] theorem setWidth_signExtend (value : BitVec w) (narrower : v ≤ u) :
    (value.signExtend u).setWidth v = value.signExtend v := by
  ext i inside
  simp [BitVec.getElem_signExtend, BitVec.getElem_setWidth, show i < u by omega]

@[rivet] theorem read_low_byte (register value : BitVec 64) :
    (register &&& 0xffffffffffffff00#64 ||| value).setWidth 8 = value.setWidth 8 := by
  ext i; simp
@[rivet] theorem write_low_byte_twice (register : BitVec 64) (first second : BitVec 8) :
    (register &&& 0xffffffffffffff00#64 ||| first.setWidth 64) &&& 0xffffffffffffff00#64 ||| second.setWidth 64 =
      register &&& 0xffffffffffffff00#64 ||| second.setWidth 64 := by
  ext i size
  have mask : (0xffffffffffffff00#64 : BitVec 64)[i] = decide (8 ≤ i) := by
    have : ∀ i (size : i < 64), (0xffffffffffffff00#64 : BitVec 64)[i] = decide (8 ≤ i) := by decide
    exact this i size
  simp only [BitVec.getElem_or, BitVec.getElem_and, mask, BitVec.getElem_setWidth]
  by_cases high : 8 ≤ i <;> simp [high, BitVec.getLsbD_of_ge]
@[rivet] theorem read_low_word (register value : BitVec 64) :
    (register &&& 0xffffffffffff0000#64 ||| value).setWidth 16 = value.setWidth 16 := by
  ext i; simp
@[rivet] theorem write_low_word_twice (register : BitVec 64) (first second : BitVec 16) :
    (register &&& 0xffffffffffff0000#64 ||| first.setWidth 64) &&& 0xffffffffffff0000#64 ||| second.setWidth 64 =
      register &&& 0xffffffffffff0000#64 ||| second.setWidth 64 := by
  ext i size
  have mask : (0xffffffffffff0000#64 : BitVec 64)[i] = decide (16 ≤ i) := by
    have : ∀ i (size : i < 64), (0xffffffffffff0000#64 : BitVec 64)[i] = decide (16 ≤ i) := by decide
    exact this i size
  simp only [BitVec.getElem_or, BitVec.getElem_and, mask, BitVec.getElem_setWidth]
  by_cases high : 16 ≤ i <;> simp [high, BitVec.getLsbD_of_ge]

end PartialRegisters

end Rivet.Internal
