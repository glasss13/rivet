module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.SimpSet
public import Rivet.Laws.Memory
@[expose] public section
namespace Rivet

/-- To check a path, read through its terminator or the 4096-byte limit, whichever comes first. -/
theorem readPath_eq_iff {memory : Memory} {pointer : BitVec 64} {path : Path} :
    readPath memory pointer = path ↔
      (readSlice memory pointer (min (path.length + 1) 4096)).takeWhile (· != 0) = path := by
  suffices ∀ xs : Path, xs = path ↔ xs.take (path.length + 1) = path by
    simpa only [readPath, List.take_takeWhile, readSlice, ← List.map_take, List.take_range]
      using this (readPath memory pointer)
  intro xs
  constructor
  · rintro rfl
    exact List.take_of_length_le (by omega)
  · intro h
    have := congrArg List.length h
    rw [List.length_take] at this
    rwa [List.take_of_length_le (by omega)] at h

attribute [rivet] syscallError List.length_nil List.length_cons
attribute [rivet] File.unread.eq_1 File.unread.eq_2 File.unread.eq_3
  FileSystem.readReady FileSystem.writeReady
  FileSystem.readable FileSystem.writable FileSystem.seek FileSystem.matchesFlags FileSystem.matchesStat
  FileSystem.put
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
      congr 1 <;> first | exact Nat.max_eq_left (fs.descriptor_lt _ _ eq) | funext i <;> split <;> simp_all

@[rivet] theorem File.put_nil (f : File) (p : Nat) : f.put p [] = f := rfl

@[rivet] theorem File.put_put (f : File) (p : Nat) (a b : List (Fin 256)) :
    (f.put p a).put (p + a.length) b = f.put p (a ++ b) := by
  by_cases ha : a = []
  · simp [File.put, ha]
  by_cases hb : b = []
  · simp [File.put, hb]
  cases f with
  | stream | pipe => simp [File.put, ha, hb]
  | regular bytes =>
    have hp : (bytes.take p ++ List.replicate (p - bytes.length) (0 : Fin 256)).length = p := by
      simp; omega
    simp only [File.put, List.isEmpty_iff, ha, hb, List.append_eq_nil_iff, and_false, ↓reduceIte]
    generalize bytes.take p ++ List.replicate (p - bytes.length) (0 : Fin 256) = p at hp ⊢
    subst hp
    simp [List.take_append, List.drop_append, List.drop_drop, Nat.add_assoc, List.take_of_length_le,
      List.drop_eq_nil_of_le]

end Rivet
