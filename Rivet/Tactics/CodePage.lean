module
public import Rivet.Loader.Exe
import all Rivet.Interpreter.Decode
@[expose] public section
namespace Rivet.Internal

-- A run of executable bytes in a single file page, beginning at a particular PC.
structure CodePage where
  data : Nat
  offset : Nat
  size : Nat

namespace CodePage

-- Stop before any segment gap, zero fill, page boundary or address wrap.
def locate (file : Exe) (pc : Nat) : List Segment → Option CodePage
  | [] => none
  | s :: rest =>
    if s.executable && !s.writable && Nat.blt pc (s.vaddr.toNat + s.memsz) then
      if Nat.ble s.vaddr.toNat pc && Nat.blt pc (s.vaddr.toNat + s.filesz) then
        let off := s.offset + (pc - s.vaddr.toNat)
        let count := min (4096 - off % 4096) (s.vaddr.toNat + min s.memsz s.filesz - pc)
        some ⟨file.pages.getD (off / 4096) 0, off % 4096, min count (2^64 - pc)⟩
      else none
    else locate file pc rest

def byte (page : CodePage) (i : Nat) : Fin 256 :=
  ⟨Nat.mod (Nat.shiftRight page.data (Nat.mul 8 (Nat.add page.offset i))) 256, Nat.mod_lt _ (by decide)⟩

private theorem lookup {file : Exe} {base : Nat} {page : CodePage} {layout : Layout}
    (found : locate file base layout.segments = some page) (i : Nat) (hi : i < page.size) :
    base + i < 2^64 ∧ file.code layout (BitVec.ofNat 64 (base + i)) = some (page.byte i) := by
  unfold Exe.code
  dsimp only
  generalize layout.segments = segs at *
  induction segs with
  | nil => simp [locate] at found
  | cons s rest ih =>
    unfold locate at found
    rw [List.find?_cons]
    split at found
    · rename_i inRange
      split at found
      · rename_i fileBacked
        simp only [Option.some.injEq] at found
        subst page
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at inRange fileBacked
        dsimp only at hi
        have bound : base + i < 2^64 := by omega
        refine ⟨bound, ?_⟩
        have addr : (BitVec.ofNat 64 (base + i)).toNat = base + i := Nat.mod_eq_of_lt bound
        simp only [addr, inRange.1.1, inRange.1.2, Bool.true_and,
          Nat.ble_eq.mpr (show s.vaddr.toNat ≤ base + i by omega),
          Nat.blt_eq.mpr (show base + i < s.vaddr.toNat + s.memsz by omega)]
        have sub : (BitVec.ofNat 64 (base + i) - s.vaddr).toNat = base + i - s.vaddr.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), addr]
        have div : (s.offset + (base + i - s.vaddr.toNat)) / 4096 =
            (s.offset + (base - s.vaddr.toNat)) / 4096 := by omega
        have mod : (s.offset + (base + i - s.vaddr.toNat)) % 4096 =
            (s.offset + (base - s.vaddr.toNat)) % 4096 + i := by omega
        simp only [Segment.memory, sub, Nat.blt_eq.mpr (show base + i - s.vaddr.toNat < s.filesz by omega),
          ↓reduceIte, Exe.u8, div, mod, byte]
        congr 1
        apply Fin.ext
        exact Nat.mod_mod _ _
      · contradiction
    · rename_i skip
      have prev := ih found
      have miss : (s.executable && !s.writable &&
          Nat.ble s.vaddr.toNat (BitVec.ofNat 64 (base + i)).toNat &&
          Nat.blt (BitVec.ofNat 64 (base + i)).toNat (s.vaddr.toNat + s.memsz)) = false := by
        rw [show (BitVec.ofNat 64 (base + i)).toNat = base + i from Nat.mod_eq_of_lt prev.1]
        apply Bool.eq_false_iff.mpr
        intro hit
        simp only [Bool.and_eq_true, Nat.blt_eq] at skip hit
        exact skip ⟨hit.1.1, by omega⟩
      rw [miss]
      exact prev

-- Giving the kernel the byte literals separately lets repeated instruction
-- prefixes share decoder reductions, even at different page offsets.
def decode (page : CodePage) (start pc : Nat) : Nat → Nat → DecodeState → List Nat → Option (Nat × Op)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | fuel + 1, i, state, b :: bs =>
    if Nat.blt (Nat.add start i) page.size && Nat.beq (page.byte (Nat.add start i)).val b then
      match feed state (Fin.ofNat 256 b) with
      | .reject => none
      | .done finish => some (i + 1, finish (BitVec.ofNat 64 (Nat.add pc (Nat.add i 1))))
      | .more next => decode page start pc fuel (Nat.add i 1) next bs
    else none

theorem fetch {file : Exe} {layout : Layout} {base : Nat} {page : CodePage}
    (found : locate file base layout.segments = some page)
    (start : Nat) (bytes : List Nat) (result : Nat × Op)
    (decoded : page.decode start (base + start) 15 0 (.opcode {}) bytes = some result) :
    (file.code layout).fetch (BitVec.ofNat 64 (base + start)) = some result := by
  suffices ∀ fuel i state bs,
      page.decode start (base + start) fuel i state bs = some result →
      Code.fetch.read (file.code layout) (BitVec.ofNat 64 (base + start)) fuel i state = some result from
    this 15 0 (.opcode {}) bytes decoded
  intro fuel
  induction fuel with
  | zero => simp [decode]
  | succ fuel ih =>
    intro i state bs h
    cases bs with
    | nil => simp [decode] at h
    | cons b bs =>
      rw [decode] at h
      split at h
      · rename_i ok
        have addr (k : Nat) : BitVec.ofNat 64 (base + start) + BitVec.ofNat 64 k =
            BitVec.ofNat 64 (base + (start + k)) := by rw [← BitVec.ofNat_add, Nat.add_assoc]
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
        have byteEq : page.byte (start + i) = Fin.ofNat 256 b := by
          rw [← ok.2]
          exact (Fin.ofNat_val_eq_self _).symm
        rw [Code.fetch.read, addr, (lookup found (start + i) ok.1).2, byteEq]
        dsimp only
        cases step : feed state (Fin.ofNat 256 b) with
        | reject => simp [step] at h
        | done finish =>
          rw [step] at h
          rw [addr, ← Nat.add_assoc]
          exact h
        | more next =>
          rw [step] at h
          exact ih (i + 1) next bs h
      · contradiction

end CodePage
end Rivet.Internal
