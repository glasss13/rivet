module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.SimpSet
public import Rivet.Laws.Regions
@[expose] public section
namespace Rivet

theorem readPath_of_readSlice {memory : Memory} {pointer : BitVec 64} {path : Path}
    (short : path.length < 4096) (nonzero : ∀ b ∈ path, b ≠ 0)
    (bytes : readSlice memory pointer (path.length + 1) = path ++ [0]) :
    readPath memory pointer = path := by
  unfold readPath
  rw [show 4096 = path.length + 1 + (4096 - (path.length + 1)) by omega,
    readSlice_add, bytes, List.append_assoc, List.takeWhile_append_of_pos (by simpa using nonzero)]
  simp

theorem Region.Same.readPath {r : Region} {m m' : Memory} {p : BitVec 64} {path : Path}
    (same : r.Same m m') (placed : r.Has p (min (path.length + 1) 4096))
    (known : readPath m p = path) : readPath m' p = path := by
  have headEq : (Rivet.readPath m' p).take (path.length + 1) = path := by
    refine Eq.trans (b := (Rivet.readPath m p).take (path.length + 1)) ?_ ?_
    · simp only [Rivet.readPath, List.take_takeWhile, Rivet.readSlice, ← List.map_take, List.take_range]
      exact congrArg (List.takeWhile (· != 0)) (same.readSlice placed).symm
    · rw [known, List.take_of_length_le (by omega)]
  have lengths := congrArg List.length headEq
  rw [List.length_take] at lengths
  rwa [List.take_of_length_le (by omega)] at headEq

attribute [rivet] List.length_nil List.length_cons
attribute [rivet] File.unread.eq_1 File.unread.eq_2
  FileSystem.readable FileSystem.writable FileSystem.seek
  FileSystem.put FileSystem.setFile FileSystem.setDescriptor
  List.drop_zero List.drop_drop Option.some.injEq Option.isSome_some Option.isSome_none iovecs readSlices storeSlices

@[rivet] theorem FileSystem.unread_consume (fs : FileSystem) (fd : BitVec 32) (n : Nat) :
    (fs.consume fd n).unread fd = (fs.unread fd).drop n := by
  cases eq : fs.descriptors fd with
  | none => simp [consume, unread, eq]
  | some d =>
    cases h : fs.contents d.file <;> simp [consume, unread, eq, setFile, setDescriptor, h, File.unread]

@[rivet] theorem FileSystem.consume_zero (fs : FileSystem) (fd : BitVec 32) : fs.consume fd 0 = fs := by
  cases eq : fs.descriptors fd with
  | none => simp [consume, eq]
  | some d =>
    cases h : fs.contents d.file <;> simp [consume, eq, h, setFile, setDescriptor] <;>
      congr 1 <;> funext i <;> split <;> simp_all

@[rivet] theorem File.put_nil (f : File) (p : Nat) : f.put p [] = f := by simp [File.put]

@[rivet] theorem File.put_put (f : File) (p : Nat) (a b : List (Fin 256)) :
    (f.put p a).put (p + a.length) b = f.put p (a ++ b) := by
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

end Rivet
