module
@[expose] public section
namespace Rivet

abbrev FileId := Nat
abbrev Path := List (Fin 256)

inductive File where
  | stream (unread written : List (Fin 256))
  | pipe (reader writer : BitVec 32) (queued : List (Fin 256))
  | regular (bytes : List (Fin 256))

inductive AccessMode where
  | readOnly
  | writeOnly
  | readWrite
  deriving DecidableEq

-- Separate opens have separate positions. Sharing a position through dup or fork is outside the model.
structure FileDescriptor where
  file : FileId
  position : Nat
  access : AccessMode
  deriving DecidableEq

structure FileSystem where
  nextId : FileId
  names : Path → Option FileId
  contents : FileId → File
  descriptors : BitVec 32 → Option FileDescriptor
  name_lt : ∀ p id, names p = some id → id < nextId
  descriptor_lt : ∀ fd d, descriptors fd = some d → d.file < nextId

def File.unread : File → Nat → List (Fin 256)
  | .stream unread _, _ => unread
  | .pipe _ _ q, _ => q
  | .regular bytes, position => bytes.drop position

def File.put (file : File) (position : Nat) (out : List (Fin 256)) : File :=
  if out.isEmpty then file else match file with
  | .stream unread written => .stream unread (written ++ out)
  | .pipe r w q => .pipe r w (q ++ out)
  | .regular bytes =>
    .regular (bytes.take position ++ List.replicate (position - bytes.length) 0 ++ out ++
      bytes.drop (position + out.length))

namespace FileSystem

def readable (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some ⟨_, _, .readOnly⟩ | some ⟨_, _, .readWrite⟩ => true
  | _ => false

def writable (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some ⟨_, _, .writeOnly⟩ | some ⟨_, _, .readWrite⟩ => true
  | _ => false

def matchesFlags (fs : FileSystem) (fd command : BitVec 32) (flags : BitVec 64) : Bool :=
  match fs.descriptors fd with
  | none => false
  | some d =>
    if command == 1#32 then flags ≤ 1#64
    else
      let mode := match d.access with
        | .readOnly => 0#64
        | .writeOnly => 1#64
        | .readWrite => 2#64
      command == 3#32 && flags < 0x80000000#64 && (flags &&& 3#64) == mode

def unread (fs : FileSystem) (fd : BitVec 32) : List (Fin 256) :=
  match fs.descriptors fd with
  | none => []
  | some d => (fs.contents d.file).unread d.position

def setDescriptor (fs : FileSystem) (fd : BitVec 32) (entry : Option FileDescriptor) : FileSystem :=
  { fs with
    nextId := max fs.nextId ((entry.map (·.file + 1)).getD 0)
    descriptors := fun other => if other = fd then entry else fs.descriptors other
    name_lt := fun p id h => Nat.lt_of_lt_of_le (fs.name_lt p id h) (Nat.le_max_left _ _)
    descriptor_lt := by
      intro other d e
      split at e
      · subst entry; exact Nat.le_max_right _ _
      · exact Nat.lt_of_lt_of_le (fs.descriptor_lt _ _ e) (Nat.le_max_left _ _) }

def setFile (fs : FileSystem) (id : FileId) (file : File) : FileSystem :=
  { fs with contents := fun other => if other = id then file else fs.contents other }

def consume (fs : FileSystem) (fd : BitVec 32) (n : Nat) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some d => match fs.contents d.file with
    | .pipe r w q => fs.setFile d.file (.pipe r w (q.drop n))
    | .stream unread written => fs.setFile d.file (.stream (unread.drop n) written)
    | .regular .. => fs.setDescriptor fd (some { d with position := d.position + n })

def put (fs : FileSystem) (fd : BitVec 32) (out : List (Fin 256)) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some d =>
    let file := fs.contents d.file
    let updated := fs.setFile d.file (file.put d.position out)
    match file with
    | .stream .. | .pipe .. => updated
    | .regular .. => updated.setDescriptor fd (some { d with position := d.position + out.length })

-- whence 0, 1 and 2 select SEEK_SET, SEEK_CUR and SEEK_END.
def seek (fs : FileSystem) (fd : BitVec 32) (offset : Int) (whence : BitVec 32) :
    Option (Nat × FileDescriptor) :=
  match fs.descriptors fd with
  | none => none
  | some d => match fs.contents d.file with
    | .stream .. | .pipe .. => none
    | .regular bytes =>
        let target := (if whence = 0#32 then 0 else if whence = 1#32 then d.position else bytes.length) + offset
        if whence ≤ 2#32 ∧ 0 ≤ target ∧ target < 2^63 then
          some (target.toNat, { d with position := target.toNat })
        else none

def newPipe (fs : FileSystem) (reader writer : BitVec 32) : FileSystem :=
  let pipe := fs.setFile fs.nextId (.pipe reader writer [])
  let opened := pipe.setDescriptor reader (some ⟨fs.nextId, 0, .readOnly⟩)
  opened.setDescriptor writer (some ⟨fs.nextId, 0, .writeOnly⟩)

def readReady (fs : FileSystem) (fd : BitVec 32) (count : Nat) : Bool :=
  count == 0 || match fs.descriptors fd with
  | some d => match fs.contents d.file with
    | .pipe _ writer [] => d.access == .writeOnly || (fs.descriptors writer).map (·.file) != some d.file
    | _ => true
  | none => true

def writeReady (fs : FileSystem) (fd : BitVec 32) (count : Nat) : Bool :=
  count == 0 || match fs.descriptors fd with
  | some d => match fs.contents d.file with
    | .pipe reader _ queued =>
      d.access == .readOnly || queued.isEmpty && count ≤ 4096 && (fs.descriptors reader).map (·.file) == some d.file
    | _ => true
  | none => true

end FileSystem
end Rivet
