module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.SimpSet
public import Rivet.Laws.Memory
@[expose] public section
namespace Rivet

theorem readPath_of_readSlice {memory : Memory} {pointer : BitVec 64} {path : Path}
    (short : path.length < 4096) (nonzero : ∀ b ∈ path, b ≠ 0)
    (bytes : readSlice memory pointer (path.length + 1) = path ++ [0]) :
    readPath memory pointer = path := by
  have untilZero (xs tail : Path) (nz : ∀ b ∈ xs, b ≠ 0) :
      (xs ++ 0 :: tail).takeWhile (· != 0) = xs := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at nz
      simp [nz.1, ih nz.2]
  unfold readPath
  rw [show 4096 = path.length + 1 + (4096 - (path.length + 1)) by omega,
    readSlice_add, bytes, List.append_assoc]
  exact untilZero path _ nonzero

attribute [rivet] File.isRegular.eq_1 File.isRegular.eq_2 File.unread.eq_1 File.unread.eq_2 File.consume.eq_1 File.consume.eq_2
  FileSystem.unread FileSystem.readable FileSystem.writable FileSystem.seek
  FileSystem.consume FileSystem.put FileSystem.transfer FileSystem.setDescriptor
  Option.isSome_some Option.isSome_none iovecs readSlices storeSlices

@[rivet] theorem File.put_nil (f : File) (p : Nat) : f.put p [] = f := by simp [File.put]

@[rivet] theorem File.put_put (f : File) (p : Nat) (a b : List (Fin 256)) : (f.put p a).put (p + a.length) b = f.put p (a ++ b) := by
  by_cases ha : a = []
  · simp [File.put, ha]
  by_cases hb : b = []
  · simp [File.put, hb]
  cases f with
  | stream => simp [File.put, ha, hb]
  | regular bytes =>
    have hp : (bytes.take p ++ List.replicate (p - bytes.length) (0 : Fin 256)).length = p := by
      simp; omega
    simp only [File.put, List.isEmpty_iff, ha, hb, List.append_eq_nil_iff, and_false, ↓reduceIte]
    generalize bytes.take p ++ List.replicate (p - bytes.length) (0 : Fin 256) = p at hp ⊢
    subst hp
    simp [List.take_append, List.drop_append, List.drop_drop, Nat.add_assoc, List.take_of_length_le,
      List.drop_eq_nil_of_le]

@[rivet] theorem File.consume_zero (f : File) : f.consume 0 = f := by cases f <;> simp [File.consume]

@[rivet] theorem File.consume_consume (f : File) (a b : Nat) : (f.consume a).consume b = f.consume (a + b) := by
  cases f <;> simp [File.consume]

@[rivet] theorem File.unread_consume (f : File) (p n : Nat) :
    (f.consume n).unread (p + n) = (f.unread p).drop n := by
  cases f <;> simp [File.consume, File.unread]

end Rivet
