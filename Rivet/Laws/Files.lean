module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.SimpSet
-- Laws of files and I/O byte vectors: `File.put`, `File.consume`, `File.unread`, `File.seek`,
-- and unfolding of literal `iovecs`/`readSlices`/`storeSlices`.
@[expose] public section
namespace Rivet

attribute [rivet] File.unread.eq_1 File.unread.eq_2 File.consume.eq_1 File.consume.eq_2 File.seek.eq_1
  File.seek.eq_2 iovecs readSlices storeSlices

@[rivet] theorem File.put_nil (f : File) : f.put [] = f := by simp [File.put]

@[rivet] theorem File.put_put (f : File) (a b : List (Fin 256)) : (f.put a).put b = f.put (a ++ b) := by
  by_cases ha : a = []
  · simp [File.put, ha]
  by_cases hb : b = []
  · simp [File.put, hb]
  cases f with
  | stream => simp [File.put, ha, hb]
  | regular bytes position =>
    have hp : (bytes.take position ++ List.replicate (position - bytes.length) (0 : Fin 256)).length = position := by
      simp; omega
    simp only [File.put, List.isEmpty_iff, ha, hb, List.append_eq_nil_iff, and_false, ↓reduceIte]
    generalize bytes.take position ++ List.replicate (position - bytes.length) (0 : Fin 256) = p at hp ⊢
    subst hp
    simp [List.take_append, List.drop_append, List.drop_drop, Nat.add_assoc, List.take_of_length_le,
      List.drop_eq_nil_of_le]

@[rivet] theorem File.consume_zero (f : File) : f.consume 0 = f := by cases f <;> simp [File.consume]

@[rivet] theorem File.consume_consume (f : File) (a b : Nat) : (f.consume a).consume b = f.consume (a + b) := by
  cases f <;> simp [File.consume, Nat.add_assoc]

@[rivet] theorem File.unread_consume (f : File) (n : Nat) : (f.consume n).unread = f.unread.drop n := by
  cases f <;> simp [File.consume, File.unread, Nat.add_comm]

end Rivet
