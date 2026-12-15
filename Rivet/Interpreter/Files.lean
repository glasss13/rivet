module
@[expose] public section
namespace Rivet

abbrev FileId := Nat
abbrev Path := List (Fin 256)

inductive File where
  | stream (unread written : List (Fin 256))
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

-- A name and any number of descriptors can refer to the same contents. Closing a descriptor
-- removes only that reference. Unreachable file ids have no observable contents.
structure FileSystem where
  names : Path → Option FileId
  contents : FileId → File
  descriptors : BitVec 32 → Option FileDescriptor

def File.isRegular : File → Bool
  | .regular .. => true
  | .stream .. => false

def File.unread : File → Nat → List (Fin 256)
  | .stream unread _, _ => unread
  | .regular bytes, position => bytes.drop position

def File.consume : File → Nat → File
  | .stream unread written, n => .stream (unread.drop n) written
  | .regular bytes, _ => .regular bytes

def File.put (file : File) (position : Nat) (out : List (Fin 256)) : File :=
  if out.isEmpty then file else match file with
  | .stream unread written => .stream unread (written ++ out)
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

def unread (fs : FileSystem) (fd : BitVec 32) : List (Fin 256) :=
  match fs.descriptors fd with
  | none => []
  | some d => (fs.contents d.file).unread d.position

def setDescriptor (fs : FileSystem) (fd : BitVec 32) (entry : Option FileDescriptor) : FileSystem :=
  { fs with descriptors := fun other => if other = fd then entry else fs.descriptors other }

-- Streams consume from their shared input. Only regular files advance the descriptor's position.
def transfer (fs : FileSystem) (fd : BitVec 32) (d : FileDescriptor) (file : File) (count : Nat) : FileSystem :=
  let updated := { fs with contents := fun id => if id = d.file then file else fs.contents id }
  match fs.contents d.file with
  | .stream .. => updated
  | .regular .. => updated.setDescriptor fd (some { d with position := d.position + count })

def consume (fs : FileSystem) (fd : BitVec 32) (n : Nat) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some d => fs.transfer fd d ((fs.contents d.file).consume n) n

def put (fs : FileSystem) (fd : BitVec 32) (out : List (Fin 256)) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some d => fs.transfer fd d ((fs.contents d.file).put d.position out) out.length

-- SEEK_SET, SEEK_CUR and SEEK_END. Return the new position and descriptor.
def seek (fs : FileSystem) (fd : BitVec 32) (offset : Int) (whence : BitVec 32) :
    Option (Nat × FileDescriptor) := do
  let d ← fs.descriptors fd
  let .regular bytes := fs.contents d.file | none
  let target := (if whence = 0#32 then 0 else if whence = 1#32 then d.position else bytes.length) + offset
  if whence ≤ 2#32 ∧ 0 ≤ target ∧ target < 2^63 then
    some (target.toNat, { d with position := target.toNat })
  else none

end FileSystem
end Rivet
