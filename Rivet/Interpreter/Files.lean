module
@[expose] public section
namespace Rivet

abbrev FileId := Nat
abbrev Path := List (Fin 256)

inductive File where
  | stream (unread written : List (Fin 256))
  | pipe (reader writer : BitVec 32) (queued : List (Fin 256))
  | regular (bytes : List (Fin 256))

def File.isRegular : File → Bool
  | .regular _ => true
  | _ => false

-- O_TRUNC empties regular files only.
def File.truncate : File → File
  | .regular _ => .regular []
  | device => device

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
  append : Bool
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

def appendFlag : BitVec 32 := 0x400#32

namespace FileSystem

def readable (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some ⟨_, _, .readOnly, _⟩ | some ⟨_, _, .readWrite, _⟩ => true
  | _ => false

def writable (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some ⟨_, _, .writeOnly, _⟩ | some ⟨_, _, .readWrite, _⟩ => true
  | _ => false

def appending (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some d => d.append
  | none => false

def matchesFcntl (fs : FileSystem) (fd command arg : BitVec 32) (result : BitVec 64) : Bool :=
  match fs.descriptors fd with
  | none => false
  | some d =>
    if command == 1#32 then result ≤ 1#64
    else if command == 3#32 then
      let mode := match d.access with
        | .readOnly => 0#64
        | .writeOnly => 1#64
        | .readWrite => 2#64
      result < 0x80000000#64 && (result &&& 3#64) == mode &&
        ((result.setWidth 32 &&& appendFlag) != 0#32) == d.append
    else match fs.contents d.file with
      | .regular .. => false
      | .pipe .. | .stream .. =>
        0#64 < result && result ≤ 0x80000000#64 &&
          (command == 1032#32 || (command == 1031#32 && arg ≤ result.setWidth 32))

def unread (fs : FileSystem) (fd : BitVec 32) : List (Fin 256) :=
  match fs.descriptors fd with
  | none => []
  | some d => (fs.contents d.file).unread d.position

def setDescriptor (fs : FileSystem) (fd : BitVec 32) (entry : Option FileDescriptor)
    (valid : ∀ d, entry = some d → d.file < fs.nextId) : FileSystem :=
  { fs with
    descriptors := fun other => if other = fd then entry else fs.descriptors other
    descriptor_lt := by
      intro other d e
      split at e
      · exact valid d e
      · exact fs.descriptor_lt _ _ e }

def close (fs : FileSystem) (fd : BitVec 32) : FileSystem :=
  fs.setDescriptor fd none (by simp)

def openFile (fs : FileSystem) (fd : BitVec 32) (path : Path) : FileSystem :=
  fs.setDescriptor fd ((fs.names path).map fun id => ⟨id, 0, .readOnly, false⟩) (by
    intro d e
    obtain ⟨id, found, rfl⟩ := Option.map_eq_some_iff.mp e
    exact fs.name_lt _ _ found)

def setPosition (fs : FileSystem) (fd : BitVec 32) (position : Nat) : FileSystem :=
  fs.setDescriptor fd ((fs.descriptors fd).map fun d => { d with position }) (by
    intro d e
    obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp e
    exact fs.descriptor_lt fd old found)

def setFile (fs : FileSystem) (id : FileId) (file : File) : FileSystem :=
  { fs with contents := fun other => if other = id then file else fs.contents other }

def consume (fs : FileSystem) (fd : BitVec 32) (n : Nat) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some d => match fs.contents d.file with
    | .pipe r w q => fs.setFile d.file (.pipe r w (q.drop n))
    | .stream unread written => fs.setFile d.file (.stream (unread.drop n) written)
    | .regular .. => fs.setPosition fd (d.position + n)

def put (fs : FileSystem) (fd : BitVec 32) (out : List (Fin 256)) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some d =>
    let file := fs.contents d.file
    match file with
    | .stream .. | .pipe .. => fs.setFile d.file (file.put d.position out)
    | .regular bytes =>
      let start := if d.append && !out.isEmpty then bytes.length else d.position
      (fs.setFile d.file (file.put start out)).setPosition fd (start + out.length)

-- whence 0, 1 and 2 select SEEK_SET, SEEK_CUR and SEEK_END.
-- A stream has no position. Seeking fails on a terminal and reports 0 on /dev/null.
def seeks (fs : FileSystem) (fd : BitVec 32) (offset : Int) (whence : BitVec 32) (position : Nat) : Bool :=
  match fs.descriptors fd with
  | none => false
  | some d => match fs.contents d.file with
    | .stream .. => position = 0
    | .pipe .. => false
    | .regular bytes =>
        let target := (if whence = 0#32 then 0 else if whence = 1#32 then d.position else bytes.length) + offset
        whence ≤ 2#32 ∧ 0 ≤ target ∧ target < 2^63 ∧ target.toNat = position

def isRegular (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some d => (fs.contents d.file).isRegular
  | none => false

def openId (fs : FileSystem) (path : Path) (output : Bool) : Option FileId :=
  if output then some ((fs.names path).getD fs.nextId) else fs.names path

def openOutput (fs : FileSystem) (fd : BitVec 32) (path : Path) (append : Bool) : FileSystem :=
  let id := (fs.names path).getD fs.nextId
  let limit := if fs.names path = none then fs.nextId + 1 else fs.nextId
  have grows : fs.nextId ≤ limit := by unfold limit; split <;> simp
  have valid : id < limit := by
    unfold id limit
    cases h : fs.names path with
    | none => exact Nat.lt_succ_self _
    | some i => simpa using fs.name_lt path i h
  { nextId := limit
    names := fun p => if p = path then some id else fs.names p
    contents := fun i =>
      if i ≠ id then fs.contents i
      else if fs.names path = none then .regular []
      else if append then fs.contents id else (fs.contents id).truncate
    descriptors := fun n => if n = fd then some ⟨id, 0, .writeOnly, append⟩ else fs.descriptors n
    name_lt := by
      intro p i h
      split at h
      · cases h; exact valid
      · exact Nat.lt_of_lt_of_le (fs.name_lt _ _ h) grows
    descriptor_lt := by
      intro n d h
      split at h
      · cases h; exact valid
      · exact Nat.lt_of_lt_of_le (fs.descriptor_lt _ _ h) grows }

def newPipe (fs : FileSystem) (reader writer : BitVec 32) : FileSystem :=
  { fs with
    nextId := fs.nextId + 1
    contents := fun id => if id = fs.nextId then .pipe reader writer [] else fs.contents id
    descriptors := fun fd =>
      if fd = reader ∨ fd = writer then
        some ⟨fs.nextId, 0, if fd = writer then .writeOnly else .readOnly, false⟩
      else fs.descriptors fd
    name_lt := fun _ _ h => Nat.lt_succ_of_lt (fs.name_lt _ _ h)
    descriptor_lt := by
      intro fd d h
      split at h
      · cases h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fs.descriptor_lt _ _ h) }

def distinctRegular (fs : FileSystem) (source target : BitVec 32) : Bool :=
  match fs.descriptors source, fs.descriptors target with
  | some src, some dst =>
    match fs.contents src.file, fs.contents dst.file with
    | .regular _, .regular _ => decide (src.file ≠ dst.file)
    | _, _ => false
  | _, _ => false

def isPipe (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some d => match fs.contents d.file with
    | .pipe .. => true
    | _ => false
  | none => false

def readReady (fs : FileSystem) (fd : BitVec 32) (count : Nat) : Bool :=
  match fs.descriptors fd with
  | some d => match fs.contents d.file with
    | .pipe _ writer queued =>
      let writerClosed := (fs.descriptors writer).map (·.file) != some d.file
      count == 0 || d.access == .writeOnly || !queued.isEmpty || writerClosed
    | _ => true
  | none => true

def writeReady (fs : FileSystem) (fd : BitVec 32) (count : Nat) (splice : Bool := false) : Bool :=
  match fs.descriptors fd with
  | some d => match fs.contents d.file with
    | .pipe reader _ queued =>
      let pipeBuf := 4096
      let readerOpen := (fs.descriptors reader).map (·.file) == some d.file
      count == 0 || d.access == .readOnly || (queued.isEmpty && readerOpen && (splice || count ≤ pipeBuf))
    | _ => true
  | none => true

end FileSystem
end Rivet
