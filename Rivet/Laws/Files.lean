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
  FileSystem.isPipe FileSystem.isRegular File.isRegular File.truncate FileSystem.openId openForOutput appendFlag
  FileSystem.readable FileSystem.writable FileSystem.appending FileSystem.seeks FileSystem.matchesFcntl FileSystem.matchesStat
  Option.getD_some Option.getD_none Option.map_some Option.map_none List.isEmpty_nil List.isEmpty_cons List.nil_append
  List.drop_zero List.drop_drop Option.some.injEq Option.isSome_some Option.isSome_none iovecs readSlices storeSlices

attribute [rivet low] FileSystem.distinctRegular.eq_def FileSystem.readReady.eq_def FileSystem.writeReady.eq_def

@[rivet] theorem Internal.pipeReader (reader writer : BitVec 32) :
    @BitVec.extractLsb' 64 0 32 (writer ++ reader) = reader := BitVec.extractLsb'_append_eq_right

@[rivet] theorem Internal.pipeWriter (reader writer : BitVec 32) :
    @BitVec.extractLsb' 64 32 32 (writer ++ reader) = writer := BitVec.extractLsb'_append_eq_left

@[rivet] theorem Internal.put_pipe (reader writer : BitVec 32) (queued out : Path) (position : Nat) :
    (File.pipe reader writer queued).put position out = .pipe reader writer (queued ++ out) := by
  cases out <;> simp [File.put]

@[rivet] theorem Internal.readReady_zero (fs : FileSystem) (fd : BitVec 32) :
    fs.readReady fd 0 = true := by
  unfold FileSystem.readReady
  split
  · split <;> rfl
  · rfl

@[rivet] theorem Internal.writeReady_zero (fs : FileSystem) (fd : BitVec 32) :
    fs.writeReady fd 0 splice = true := by
  unfold FileSystem.writeReady
  split
  · split <;> rfl
  · rfl

@[rivet] theorem FileSystem.unread_consume (fs : FileSystem) (fd : BitVec 32) (n : Nat) :
    (fs.consume fd n).unread fd = (fs.unread fd).drop n := by
  cases eq : fs.descriptors fd with
  | none => simp [consume, unread, eq]
  | some d =>
    cases h : fs.contents d.file <;> simp [consume, unread, eq, setFile, setPosition, setDescriptor, h, File.unread]

@[rivet] theorem FileSystem.consume_zero (fs : FileSystem) (fd : BitVec 32) : fs.consume fd 0 = fs := by
  cases eq : fs.descriptors fd with
  | none => simp [consume, eq]
  | some d =>
    cases h : fs.contents d.file <;> simp [consume, eq, h, setFile, setPosition, setDescriptor] <;>
      congr 1 <;> funext i <;> split <;> simp_all

@[rivet] theorem Internal.put_end (bytes out : List (Fin 256)) :
    (File.regular bytes).put bytes.length out = .regular (bytes ++ out) := by
  cases out <;> simp [File.put, List.drop_eq_nil_of_le]

namespace Internal.FileSystem
open Rivet.FileSystem
variable (fs : FileSystem) (fd : BitVec 32) (n : Nat) (bytes : Path)

@[rivet] theorem consume_preserves :
    (fs.consume fd n).names = fs.names ∧ (fs.consume fd n).nextId = fs.nextId := by
  unfold FileSystem.consume
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

@[rivet] theorem put_preserves :
    (fs.put fd bytes).names = fs.names ∧ (fs.put fd bytes).nextId = fs.nextId := by
  unfold FileSystem.put
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl⟩

@[rivet] theorem consume_consume (a b : Nat) :
    (fs.consume fd a).consume fd b = fs.consume fd (a + b) := by
  cases eq : fs.descriptors fd with
  | none => simp [consume, eq]
  | some d =>
    cases h : fs.contents d.file <;>
      simp +contextual [consume, eq, h, setFile, setPosition, setDescriptor, List.drop_drop, Nat.add_assoc]

@[rivet] theorem put_nil : fs.put fd [] = fs := by
  cases eq : fs.descriptors fd with
  | none => simp [put, eq]
  | some d =>
    cases h : fs.contents d.file <;>
      simp [put, eq, h, setFile, setPosition, setDescriptor, File.put] <;>
      congr 1 <;> funext i <;> split <;> simp_all

@[rivet] theorem put_put (a b : List (Fin 256)) :
    (fs.put fd a).put fd b = fs.put fd (a ++ b) := by
  by_cases ha : a = []
  · rw [ha, put_nil, List.nil_append]
  by_cases hb : b = []
  · rw [hb, put_nil, List.append_nil]
  cases eq : fs.descriptors fd with
  | none => simp [put, eq]
  | some d =>
    cases h : fs.contents d.file with
    | stream | pipe =>
      simp +contextual [put, eq, h, setFile, File.put, ha, hb, List.append_assoc]
    | regular bytes =>
      cases ap : d.append with
      | true =>
        simp +contextual [put, eq, h, ap, setFile, setPosition, setDescriptor,
          ha, hb, Internal.put_end, -List.length_append]
        simp [Nat.add_assoc]
      | false =>
        simp +contextual [put, eq, h, ap, setFile, setPosition, setDescriptor,
          ha, hb, File.put, -List.append_assoc, -List.length_append]
        generalize hbefore : bytes.take d.position ++ List.replicate (d.position - bytes.length) 0 = before
        have size : before.length = d.position := by rw [← hbefore]; simp; omega
        simp [← size, List.take_append, List.drop_append, List.drop_drop, Nat.add_assoc, List.take_of_length_le,
          List.drop_eq_nil_of_le]

theorem fields {a b : FileSystem} (h : a = b) :
    a.nextId = b.nextId ∧ a.names = b.names ∧ a.contents = b.contents ∧ a.descriptors = b.descriptors := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

@[rivet] abbrev setDescriptor (entry : Option FileDescriptor) (ok : ∀ d, entry = some d → d.file < fs.nextId) :=
  fields (FileSystem.setDescriptor.eq_def fs fd entry ok)
@[rivet] abbrev close := fields (FileSystem.close.eq_def fs fd)
@[rivet] abbrev openFile := fields (FileSystem.openFile.eq_def fs fd bytes)
@[rivet] abbrev openOutput (append : Bool) := fields (FileSystem.openOutput.eq_def fs fd bytes append)
@[rivet] abbrev setPosition := fields (FileSystem.setPosition.eq_def fs fd n)
@[rivet] abbrev setFile (id : FileId) (file : File) := fields (FileSystem.setFile.eq_def fs id file)
@[rivet] abbrev newPipe (r w : BitVec 32) := fields (FileSystem.newPipe.eq_def fs r w)

@[rivet] abbrev contents_put := congrArg FileSystem.contents (FileSystem.put.eq_def fs fd bytes)
@[rivet] abbrev descriptors_put := congrArg FileSystem.descriptors (FileSystem.put.eq_def fs fd bytes)
@[rivet] abbrev contents_consume := congrArg FileSystem.contents (FileSystem.consume.eq_def fs fd n)
@[rivet] abbrev descriptors_consume := congrArg FileSystem.descriptors (FileSystem.consume.eq_def fs fd n)
end Internal.FileSystem
end Rivet
