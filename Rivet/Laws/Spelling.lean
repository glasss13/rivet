module
public import Rivet.Laws.SimpSet
public meta import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public meta import Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec
public meta import Lean.Meta.CtorRecognizer
public meta import Lean.Meta.Sym.LitValues
-- One spelling for what `rivet_step` states: conditions as comparisons, literal offsets
-- folded, and register parts read back as the value written. Rivet's tactics use these through the
-- `rivet` set; proofs never name them.
@[expose] public section
namespace Rivet.Internal

attribute [rivet] BitVec.setWidth_setWidth_of_le BitVec.setWidth_eq
  BitVec.xor_self BitVec.and_self BitVec.sub_self BitVec.setWidth_zero BitVec.sub_zero
  BitVec.zero_add BitVec.one_mul BitVec.mul_one BitVec.lt_irrefl
  and_self or_false false_or or_true true_or and_true true_and and_false false_and
  not_true_eq_false not_false_eq_true eq_self
  Bool.false_eq_true Bool.true_eq_false
  decide_eq_true_eq decide_eq_false_iff_not beq_iff_eq beq_eq_false_iff_ne ne_eq Classical.not_not
  Bool.not_eq_true' Bool.and_eq_true Bool.or_eq_true Bool.and_true BitVec.not_lt BitVec.not_le
  true_implies false_implies Nat.add_zero
  List.all_nil List.all_cons List.map_nil List.map_cons List.sum_nil List.sum_cons

-- Skip writes to other registers by comparing visible constructors. Unfolding arbitrary
-- equations here can recurse through large arithmetic expressions.
simproc [rivet] distinctConstructors (_ = _) := fun e => do
  let_expr Eq _ lhs rhs := e | return .continue
  let some left ← Lean.Meta.isConstructorApp? lhs | return .continue
  let some right ← Lean.Meta.isConstructorApp? rhs | return .continue
  if left.name == right.name then return .continue
  reduceCtorEq e
simproc ↓ [rivet] decidedIte (ite _ _ _) := reduceIte

-- Literals are evaluated: `8 + 56`, `16 % 32`, `8 ≤ 56`, `3 + -1 : Int`, `1#64 = 0#64`, `(65546#32).toInt`.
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
-- A comparison of two literals is decided; nothing else is rearranged, which is `lia`'s work.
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
dsimproc [rivet] intBEq ((_ : Int) == _) := Int.reduceBEq
dsimproc [rivet] intBNe ((_ : Int) != _) := Int.reduceBNe
dsimproc [rivet] intPow ((_ ^ _ : Int)) := Int.reducePow
dsimproc [rivet] intToNat (Int.toNat _) := Int.reduceToNat
simproc [rivet] intLe ((_ : Int) ≤ _) := Int.reduceLE
simproc [rivet] intLt ((_ : Int) < _) := Int.reduceLT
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
attribute [rivet] Bool.not_true Bool.not_false

attribute [rivet] BitVec.extractLsb'_eq_self

-- A byte register below bit 8 is its parent shifted by zero.
attribute [rivet] BitVec.ushiftRight_zero BitVec.shiftLeft_zero

-- Literal displacements: `BitVec.ofInt 64 (-8)` becomes a subtraction of `8#64` before `wordNeg`
-- evaluates the negation, and a zero displacement is dropped.
attribute [rivet] BitVec.ofInt_ofNat BitVec.ofInt_neg BitVec.add_neg_eq_sub
  BitVec.add_zero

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

@[rivet] theorem le_and_ne_iff_lt {a b : BitVec w} : (b ≤ a ∧ ¬a = b) ↔ b < a := by
  bv_omega
@[rivet] theorem lt_or_eq_iff_le {a b : BitVec w} : (a < b ∨ a = b) ↔ a ≤ b := by
  bv_omega

-- Signed conditions after a subtraction or comparison: SF = OF is `y ≤ x` as signed numbers.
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
@[rivet] theorem msb_eq_ssubOverflow_zero_iff (x : BitVec w) :
    (x.msb = x.ssubOverflow 0#w) ↔ 0 ≤ x.toInt := by
  simpa using msb_sub_eq_ssubOverflow_iff x 0

@[rivet] theorem toInt_lt_or_eq_iff_le {x y : BitVec w} : (x.toInt < y.toInt ∨ x = y) ↔ x.toInt ≤ y.toInt := by
  rw [← BitVec.toInt_inj]; omega
@[rivet] theorem toInt_le_and_ne_iff_lt {x y : BitVec w} : (y.toInt ≤ x.toInt ∧ ¬x = y) ↔ y.toInt < x.toInt := by
  rw [← BitVec.toInt_inj]; omega
-- The same, where one side is a literal and its `toInt` is already a number.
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

@[rivet] theorem read_low_byte (register : BitVec 64) (value : BitVec 8) :
    (register &&& 0xffffffffffffff00#64 ||| value.setWidth 64).setWidth 8 = value := by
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
@[rivet] theorem read_low_word (register : BitVec 64) (value : BitVec 16) :
    (register &&& 0xffffffffffff0000#64 ||| value.setWidth 64).setWidth 16 = value := by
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

end Rivet.Internal
