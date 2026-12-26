module
public import Rivet.Interpreter.Memory
public import Rivet.Laws.Arithmetic
import all Rivet.Interpreter.Memory
-- The store laws compare half-open ranges of natural addresses and require a nonwrapping read.
-- Splitting reads and comparing them as words work across address wraparound.
@[expose] public section
namespace Rivet

abbrev RangesApart (low high otherLow otherHigh : Nat) : Prop :=
  high ≤ otherLow ∨ otherHigh ≤ low ∨ high ≤ low ∨ otherHigh ≤ otherLow

theorem readSlice_add {memory : Memory} {address : BitVec 64} (first second : Nat) :
    readSlice memory address (first + second) =
      readSlice memory address first ++ readSlice memory (address + BitVec.ofNat 64 first) second := by
  simp [readSlice, List.range_add, List.map_map, Function.comp_def,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem readSlice_storeBytes_inside {memory bytes : Memory}
    {base address : BitVec 64} {length size : Nat}
    (start : base.toNat ≤ address.toNat) (finish : address.toNat + size ≤ base.toNat + length)
    (fits : address.toNat + size ≤ 2^64) :
    readSlice (memory.storeBytes base length bytes) address size = readSlice bytes address size := by
  refine List.map_congr_left fun offset member => ?_
  rw [List.mem_range] at member
  exact ite_eq_left (by constructor <;> bv_omega)

theorem readSlice_storeBytes_apart {memory bytes : Memory}
    {base address : BitVec 64} {length size : Nat}
    (apart : RangesApart address.toNat (address.toNat + size) base.toNat (base.toNat + length))
    (fits : address.toNat + size ≤ 2^64) :
    readSlice (memory.storeBytes base length bytes) address size = readSlice memory address size := by
  refine List.map_congr_left fun offset member => ?_
  rw [List.mem_range] at member
  exact ite_eq_right (by unfold RangesApart at apart; bv_omega)

/-- Read the available bytes starting at `offset`, then the original memory for any remaining bytes. -/
theorem readSlice_bytesAt {bytes : List (Fin 256)} {base : BitVec 64} {rest : Memory}
    {address : BitVec 64} (offset : Nat) {size : Nat}
    (place : address = base + BitVec.ofNat 64 offset) (fits : offset + size ≤ 2^64) :
    readSlice (bytesAt bytes base rest) address size =
      (bytes.drop offset).take size ++ (readSlice rest address size).drop (bytes.length - offset) := by
  apply List.ext_getElem (by simp [readSlice]; omega)
  intro index inSlice inResult
  have bound : index < size := by simpa [readSlice] using inSlice
  have position : (address + BitVec.ofNat 64 index - base).toNat = offset + index := by bv_omega
  rw [List.getElem_append]
  simp only [readSlice, List.getElem_map, List.getElem_range, bytesAt, position]
  split
  · rename_i inBytes
    rw [List.length_take, List.length_drop] at inBytes
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem_take, List.getElem_drop]
  · rename_i pastBytes
    rw [List.length_take, List.length_drop] at pastBytes
    rw [List.getElem?_eq_none (by omega), Option.getD_none, List.getElem_drop, List.getElem_map,
      List.getElem_range, List.length_take, List.length_drop]
    congr 3
    omega

private theorem foldr_testBit (byte : Nat → Fin 256) (size index : Nat) :
    ((List.range size).foldr (fun offset value => (byte offset).val + 256 * value) 0).testBit index =
      (decide (index < 8 * size) && (byte (index / 8)).val.testBit (index % 8)) := by
  induction size generalizing byte index with
  | zero => simp
  | succ size ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_comm,
      Nat.testBit_two_pow_mul_add (i := 8) _ (byte 0).isLt, ih fun offset => byte (offset + 1)]
    split
    · next low => simp [Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low, show index < 8 * (size + 1) by omega]
    · next high =>
      rw [show (index - 8) / 8 + 1 = index / 8 by omega, show (index - 8) % 8 = index % 8 by omega]
      congr 2
      simp only [eq_iff_iff]
      omega

private theorem readLittleEndian_getLsbD (memory : Memory) (address : BitVec 64) (size index : Nat) :
    (readLittleEndian memory address size).getLsbD index =
      (decide (index < 8 * size) && (memory (address + BitVec.ofNat 64 (index / 8))).val.testBit (index % 8)) := by
  simp [readLittleEndian, BitVec.getLsbD_ofNat, foldr_testBit fun offset => memory (address + BitVec.ofNat 64 offset)]

theorem readLittleEndian_littleEndianAt {value : BitVec n} {base address : BitVec 64} (offset : Nat) {size : Nat}
    (place : address = base + BitVec.ofNat 64 offset) (fits : offset + size ≤ 2^64) :
    readLittleEndian (littleEndianAt value base) address size =
      value.extractLsb' (8 * offset) (8 * size) := by
  subst address
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  have distance : (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 (index / 8) - base).toNat = offset + index / 8 := by bv_omega
  rw [readLittleEndian_getLsbD, BitVec.getLsbD_extractLsb']
  simp only [littleEndianAt, distance, bound, decide_true, Bool.true_and, Nat.testBit_mod_two_pow _ 8,
    show 256 = 2^8 by rfl, Nat.testBit_shiftRight, show index % 8 < 8 by omega, BitVec.getLsbD,
    show 8 * (offset + index / 8) + index % 8 = 8 * offset + index by omega]

theorem readLittleEndian_one {memory : Memory} {address : BitVec 64} :
    readLittleEndian memory address 1 = BitVec.ofFin (memory address) := by
  apply BitVec.eq_of_toNat_eq
  simp [readLittleEndian]

theorem readLittleEndian_extract {memory : Memory} {address : BitVec 64} {offset size : Nat} (total : Nat)
    (inside : offset + size ≤ total) :
    readLittleEndian memory (address + BitVec.ofNat 64 offset) size =
      (readLittleEndian memory address total).extractLsb' (8 * offset) (8 * size) := by
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  simp only [readLittleEndian_getLsbD, BitVec.getLsbD_extractLsb', bound, decide_true, Bool.true_and,
    show 8 * offset + index < 8 * total by omega, show (8 * offset + index) / 8 = offset + index / 8 by omega,
    Nat.mul_add_mod, BitVec.ofNat_add, BitVec.add_assoc]

theorem readSlice_eq_iff_readLittleEndian {first second : Memory} {firstAddress secondAddress : BitVec 64} {size : Nat} :
    readSlice first firstAddress size = readSlice second secondAddress size ↔
      readLittleEndian first firstAddress size = readLittleEndian second secondAddress size := by
  constructor
  · intro same
    simpa [readSlice, readLittleEndian, List.foldr_map] using
      congrArg (fun bytes => BitVec.ofNat (8 * size) (bytes.foldr (fun byte value => byte.val + 256 * value) 0)) same
  · intro same
    refine List.map_congr_left fun offset member => ?_
    have bound := List.mem_range.mp member
    apply BitVec.ofFin.inj (w := 8)
    rw [← readLittleEndian_one, ← readLittleEndian_one, readLittleEndian_extract size bound, readLittleEndian_extract size bound, same]

namespace Internal

theorem permits_zero (kernel : Kernel) (test : Access → Bool) (base : BitVec 64) :
    permits kernel test base 0 = true := by
  simp [permits, Nat.le_of_lt base.isLt]

theorem permits_iff {kernel : Kernel} {test : Access → Bool} {base : BitVec 64} {length : Nat} :
    permits kernel test base length = true ↔
      base.toNat + length ≤ 2^64 ∧
        ∀ address, base.toNat ≤ address.toNat → address.toNat < base.toNat + length →
          test (kernel.access address) = true := by
  simp only [permits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨fits, each⟩
    refine ⟨fits, fun address start finish => ?_⟩
    have same : base + BitVec.ofNat 64 (address.toNat - base.toNat) = address := by bv_omega
    rw [← same]
    exact each _ (by omega)
  · intro ⟨fits, each⟩
    exact ⟨fits, fun offset bound => each _ (by bv_omega) (by bv_omega)⟩

theorem readLittleEndian_of_readSlice {memory : Memory} {address : BitVec 64} {size : Nat}
    {bytes : List (Fin 256)} (same : readSlice memory address size = bytes)
    {value : BitVec (8 * size)}
    (folded : BitVec.ofNat (8 * size) (bytes.foldr (fun b v => b.val + 256 * v) 0) = value := by rfl) :
    readLittleEndian memory address size = value := by
  subst same; subst folded
  simp only [readLittleEndian, readSlice, List.foldr_map]

end Internal

end Rivet
