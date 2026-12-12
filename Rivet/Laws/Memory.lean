module
public import Rivet.Interpreter.Memory
import all Rivet.Interpreter.Memory
-- Laws of flat memory: stores and little-endian reads. A range is an interval of `toNat` values. A
-- read that ends past 2^64 wraps around, so the laws about reads ask it not to. Every bound is an
-- argument you give.
@[expose] public section
namespace Rivet

-- Half-open ranges share no byte if one ends at or before the other starts or either is empty.
abbrev RangesApart (low high otherLow otherHigh : Nat) : Prop :=
  high ≤ otherLow ∨ otherHigh ≤ low ∨ high ≤ low ∨ otherHigh ≤ otherLow

private theorem foldr_bytes {first second : Nat → Nat} {size : Nat}
    (same : ∀ offset < size, first offset = second offset) :
    (List.range size).foldr (fun offset value => first offset + 256 * value) 0 =
      (List.range size).foldr (fun offset value => second offset + 256 * value) 0 := by
  have each : ∀ offsets : List Nat, (∀ offset ∈ offsets, offset < size) →
      offsets.foldr (fun offset value => first offset + 256 * value) 0 =
        offsets.foldr (fun offset value => second offset + 256 * value) 0 := by
    intro offsets bounded
    induction offsets with
    | nil => rfl
    | cons offset rest inductionHypothesis =>
      simp only [List.foldr_cons]
      rw [same offset (bounded offset List.mem_cons_self),
        inductionHypothesis (fun other member => bounded other (List.mem_cons_of_mem _ member))]
  exact each _ (fun offset member => List.mem_range.mp member)

private theorem readBytes_offsets_congr {first second : Memory} {address : BitVec 64} {size : Nat}
    (same : ∀ offset < size, first (address + BitVec.ofNat 64 offset) = second (address + BitVec.ofNat 64 offset)) :
    readBytes first address size = readBytes second address size := by
  unfold readBytes
  rw [foldr_bytes (fun offset bound => congrArg Fin.val (same offset bound))]

theorem readBytes_congr {first second : Memory} {firstAddress secondAddress : BitVec 64} {size : Nat}
    (same : readSlice first firstAddress size = readSlice second secondAddress size) :
    readBytes first firstAddress size = readBytes second secondAddress size := by
  unfold readBytes
  rw [foldr_bytes fun offset bound => by
    have := congrArg (·[offset]?) same
    simp [readSlice, List.getElem?_range bound] at this
    exact congrArg Fin.val this]

private theorem Memory.read_storeBytes_outside {memory : Memory} {base : BitVec 64} {length : Nat} {bytes : Memory}
    {address : BitVec 64}
    (outside : address.toNat < base.toNat ∨ base.toNat + length ≤ address.toNat) :
    (memory.storeBytes base length bytes) address = memory address := by
  have away : ¬ (base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + length) := by omega
  simp only [Memory.storeBytes, away, ↓reduceIte]

theorem Memory.readSlice_storeBytes_outside (memory : Memory) (bytes : Memory)
    {base address : BitVec 64} {length size : Nat}
    (outside : RangesApart address.toNat (address.toNat + size) base.toNat (base.toNat + length))
    (fits : address.toNat + size ≤ 2^64) :
    readSlice (memory.storeBytes base length bytes) address size = readSlice memory address size := by
  refine List.map_congr_left fun offset member => ?_
  rw [List.mem_range] at member
  exact Memory.read_storeBytes_outside (by bv_omega)

-- A read of the bytes a store laid out from its start reads them.
theorem Memory.readSlice_stored (memory rest : Memory) {bytes : List (Fin 256)} {base : BitVec 64}
    {length size : Nat} (whole : bytes.length = size) (inside : size ≤ length)
    (fits : base.toNat + length ≤ 2^64) :
    readSlice (memory.storeBytes base length (bytesAt bytes base rest)) base size = bytes := by
  subst whole
  apply List.ext_getElem (by simp [readSlice])
  intro offset inSlice inBytes
  have stored : base.toNat ≤ (base + BitVec.ofNat 64 offset).toNat ∧
      (base + BitVec.ofNat 64 offset).toNat < base.toNat + length := by bv_omega
  have at_ : (base + BitVec.ofNat 64 offset - base).toNat = offset := by bv_omega
  simp only [readSlice, List.getElem_map, List.getElem_range, Memory.storeBytes, stored, and_self,
    ↓reduceIte, bytesAt, at_, List.getElem?_eq_getElem inBytes, Option.getD_some]

private theorem readBytes_storeBytes_inside (memory : Memory) (bytes : Memory)
    {base address : BitVec 64} {length size : Nat}
    (start : base.toNat ≤ address.toNat)
    (finish : address.toNat + size ≤ base.toNat + length)
    (fits : address.toNat + size ≤ 2^64) :
    readBytes (memory.storeBytes base length bytes) address size = readBytes bytes address size := by
  apply readBytes_offsets_congr
  intro offset bound
  have stored : base.toNat ≤ (address + BitVec.ofNat 64 offset).toNat ∧
      (address + BitVec.ofNat 64 offset).toNat < base.toNat + length := by bv_omega
  simp only [Memory.storeBytes, stored, and_self, ↓reduceIte]

private theorem foldr_littleEndian (value offset size : Nat) :
    (List.range size).foldr (fun index rest => value / 256^(offset + index) % 256 + 256 * rest) 0 =
      value / 256^offset % 256^size := by
  induction size generalizing offset with
  | zero => simp [Nat.mod_one]
  | succ size inductionHypothesis =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have shifted : (fun index rest => value / 256^(offset + (index + 1)) % 256 + 256 * rest) =
        (fun index rest => value / 256^((offset + 1) + index) % 256 + 256 * rest) := by
      funext index rest
      rw [show offset + (index + 1) = (offset + 1) + index by omega]
    simp only [Nat.succ_eq_add_one, Nat.add_zero]
    rw [shifted, inductionHypothesis (offset + 1), Nat.pow_succ 256 size, Nat.mul_comm _ 256,
      Nat.mod_mul, Nat.pow_succ 256 offset, ← Nat.div_div_eq_div_mul]

/-- Read a word from a little-endian encoding at a known byte offset. -/
theorem readBytes_littleEndianAt (value : BitVec n) (base address : BitVec 64) (offset size : Nat)
    (place : address = base + BitVec.ofNat 64 offset) (fits : offset + size ≤ 2^64) :
    readBytes (littleEndianAt value base) address size =
      value.extractLsb' (8 * offset) (8 * size) := by
  subst address
  apply BitVec.eq_of_toNat_eq
  simp only [readBytes, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [foldr_bytes (second := fun index => value.toNat / 256^(offset + index) % 256) (fun index bound => by
    simp only [littleEndianAt]
    congr 3
    bv_omega)]
  rw [foldr_littleEndian, Nat.pow_mul, Nat.pow_mul]
  simp only [Nat.reducePow, Nat.mod_mod]

-- A read inside a store reads those bytes of the value stored.
theorem Memory.readBytes_stored (memory : Memory) (value : BitVec n)
    {stored pointer : BitVec 64} {length size : Nat} (offset : Nat)
    (start : pointer.toNat = stored.toNat + offset)
    (inside : offset + size ≤ length)
    (fits : pointer.toNat + size ≤ 2^64) :
    readBytes (memory.storeBytes stored length (littleEndianAt value stored)) pointer size =
      value.extractLsb' (8 * offset) (8 * size) := by
  rw [readBytes_storeBytes_inside _ _ (by omega) (by omega) fits]
  exact readBytes_littleEndianAt value stored pointer offset size (by bv_omega) (by omega)

private theorem foldr_bytes_lt {byte : Nat → Nat} (offsets : List Nat) (small : ∀ offset, byte offset < 256) :
    offsets.foldr (fun offset value => byte offset + 256 * value) 0 < 256 ^ offsets.length := by
  induction offsets with
  | nil => simp
  | cons offset rest inductionHypothesis =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    have := small offset
    omega

private theorem readBytes_succ_toNat (memory : Memory) (address : BitVec 64) (size : Nat) :
    (readBytes memory address (size + 1)).toNat =
      (memory address).val + 256 * (readBytes memory (address + 1#64) size).toNat := by
  have small : ∀ (start : BitVec 64) (offset : Nat), (memory (start + BitVec.ofNat 64 offset)).val < 256 :=
    fun _ _ => (memory _).isLt
  simp only [readBytes, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa [Nat.pow_mul] using foldr_bytes_lt (List.range (size + 1)) (small address)),
    Nat.mod_eq_of_lt (by simpa [Nat.pow_mul] using foldr_bytes_lt (List.range size) (small (address + 1#64))),
    List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
  simp only [BitVec.add_zero]
  congr 2
  apply foldr_bytes
  intro offset _
  congr 2
  bv_omega

theorem readBytes_one (memory : Memory) (address : BitVec 64) :
    readBytes memory address 1 = BitVec.ofNat 8 (memory address).val := by
  simp [readBytes]

theorem readBytes_succ (memory : Memory) (address : BitVec 64) (size : Nat) :
    readBytes memory address (size + 1) =
      readBytes memory (address + 1#64) size ++ BitVec.ofNat 8 (memory address).val := by
  apply BitVec.eq_of_toNat_eq
  have byte := (memory address).isLt
  rw [readBytes_succ_toNat, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

private theorem readBytes_add_toNat (memory : Memory) (address : BitVec 64) (first second : Nat) :
    (readBytes memory address (first + second)).toNat =
      (readBytes memory address first).toNat +
        256 ^ first * (readBytes memory (address + BitVec.ofNat 64 first) second).toNat := by
  induction first generalizing address with
  | zero => simp [readBytes]
  | succ first ih =>
    rw [Nat.succ_add, readBytes_succ_toNat, readBytes_succ_toNat, ih (address + 1#64),
      BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 1 + first = first + 1 by omega,
      Nat.pow_succ, Nat.mul_comm (256 ^ first) 256, Nat.mul_add, Nat.mul_assoc]
    omega

-- Any sub-range of a little-endian read is the corresponding bit-slice of the enclosing read.
theorem readBytes_extract (memory : Memory) (address : BitVec 64) (offset size total : Nat)
    (inside : offset + size ≤ total) :
    readBytes memory (address + BitVec.ofNat 64 offset) size =
      (readBytes memory address total).extractLsb' (8 * offset) (8 * size) := by
  apply BitVec.eq_of_toNat_eq
  have split : total = offset + (size + (total - (offset + size))) := by omega
  have lowLt : (readBytes memory address offset).toNat < 256 ^ offset := by
    simpa [Nat.pow_mul] using (readBytes memory address offset).isLt
  have midLt : (readBytes memory (address + BitVec.ofNat 64 offset) size).toNat < 256 ^ size := by
    simpa [Nat.pow_mul] using (readBytes memory (address + BitVec.ofNat 64 offset) size).isLt
  have pos : 0 < 256 ^ offset := Nat.pow_pos (by omega)
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [split, readBytes_add_toNat, readBytes_add_toNat, Nat.pow_mul, Nat.pow_mul]
  change _ = (_ / 256 ^ offset) % 256 ^ size
  rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lowLt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt midLt]

-- Laws Rivet's tactics build proofs with. Proofs never name them.
namespace Internal

-- An offset is a plain number; inside an address it is `BitVec.ofNat 64 offset`, which `lia` reads
-- through this theorem.
@[lia =] theorem toNat_ofNat_of_lt {w n : Nat} (small : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem allPermitted_eq_true {kernel : Kernel} {test : Access → Bool} {base : BitVec 64} {start count : Nat} :
    allPermitted kernel test base start count = true ↔
      ∀ offset < count, test (kernel.access (base + BitVec.ofNat 64 (start + offset))) = true := by
  induction count generalizing start with
  | zero => simp [allPermitted]
  | succ count ih =>
    simp only [allPermitted, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨here, rest⟩ offset bound
      cases offset with
      | zero => simpa using here
      | succ offset =>
        have := rest offset (by omega)
        rwa [show start + (offset + 1) = start + 1 + offset by omega]
    · intro each
      refine ⟨by simpa using each 0 (by omega), fun offset bound => ?_⟩
      have := each (offset + 1) (by omega)
      rwa [show start + 1 + offset = start + (offset + 1) by omega]

theorem permits_zero (kernel : Kernel) (test : Access → Bool) (base : BitVec 64) :
    permits kernel test base 0 = true := by
  simp [permits, allPermitted, Nat.le_of_lt base.isLt]

theorem permits_iff {kernel : Kernel} {test : Access → Bool} {base : BitVec 64} {length : Nat} :
    permits kernel test base length = true ↔
      base.toNat + length ≤ 2^64 ∧
        ∀ address, base.toNat ≤ address.toNat → address.toNat < base.toNat + length →
          test (kernel.access address) = true := by
  simp only [permits, Bool.and_eq_true, decide_eq_true_eq, allPermitted_eq_true, Nat.zero_add]
  constructor
  · intro ⟨fits, each⟩
    refine ⟨fits, fun address start finish => ?_⟩
    have same : base + BitVec.ofNat 64 (address.toNat - base.toNat) = address := by bv_omega
    rw [← same]
    exact each _ (by omega)
  · intro ⟨fits, each⟩
    exact ⟨fits, fun offset bound => each _ (by bv_omega) (by bv_omega)⟩

theorem readBytes_congr {first second : Memory} {address : BitVec 64} {size : Nat}
    (agree : ∀ other, address.toNat ≤ other.toNat → other.toNat < address.toNat + size → first other = second other)
    (fits : address.toNat + size ≤ 2^64) :
    readBytes first address size = readBytes second address size := by
  apply readBytes_offsets_congr
  intro offset bound
  exact agree _ (by bv_omega) (by bv_omega)

theorem readBytes_of_readSlice {memory : Memory} {address : BitVec 64} {size : Nat}
    {bytes : List (Fin 256)} (same : readSlice memory address size = bytes)
    {value : BitVec (8 * size)}
    (folded : BitVec.ofNat (8 * size) (bytes.foldr (fun b v => b.val + 256 * v) 0) = value := by rfl) :
    readBytes memory address size = value := by
  subst same; subst folded
  simp only [readBytes, readSlice, List.foldr_map]

end Internal

end Rivet
