module
@[expose] public section
namespace Rivet

abbrev FileId := Nat
abbrev OpenId := Nat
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

-- Separate opens have separate positions. Descriptors for one open file, as after `>out 2>&1`, share its position.
structure OpenFile where
  file : FileId
  position : Nat
  access : AccessMode
  append : Bool
  deriving DecidableEq

structure FileSystem where
  nextId : Nat
  names : Path → Option FileId
  contents : FileId → File
  opens : OpenId → OpenFile
  descriptors : BitVec 32 → Option OpenId
  name_lt : ∀ p id, names p = some id → id < nextId
  descriptor_lt : ∀ fd o, descriptors fd = some o → o < nextId ∧ (opens o).file < nextId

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
  | some o => match (fs.opens o).access with
    | .writeOnly => false
    | _ => true
  | none => false

def writable (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some o => match (fs.opens o).access with
    | .readOnly => false
    | _ => true
  | none => false

def appending (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some o => (fs.opens o).append
  | none => false

def matchesFcntl (fs : FileSystem) (fd command arg : BitVec 32) (result : BitVec 64) : Bool :=
  match fs.descriptors fd with
  | none => false
  | some o =>
    let d := fs.opens o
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
  | some o => (fs.contents (fs.opens o).file).unread (fs.opens o).position

def close (fs : FileSystem) (fd : BitVec 32) : FileSystem :=
  { fs with
    descriptors := fun other => if other = fd then none else fs.descriptors other
    descriptor_lt := by
      intro other o e
      split at e
      · contradiction
      · exact fs.descriptor_lt _ _ e }

def openFile (fs : FileSystem) (fd : BitVec 32) (path : Path) (access : AccessMode := .readOnly)
    (append : Bool := false) : FileSystem :=
  { fs with
    nextId := fs.nextId + 1
    opens := fun o => if o = fs.nextId then ⟨(fs.names path).getD fs.nextId, 0, access, append⟩ else fs.opens o
    descriptors := fun other => if other = fd then some fs.nextId else fs.descriptors other
    name_lt := fun _ _ h => Nat.lt_succ_of_lt (fs.name_lt _ _ h)
    descriptor_lt := by
      intro other o e
      split at e
      · cases e
        cases h : fs.names path with
        | none => simp
        | some id => simpa using Nat.lt_succ_of_lt (fs.name_lt _ _ h)
      · have old := fs.descriptor_lt _ _ e
        simp only [Nat.ne_of_lt old.1, ↓reduceIte]
        exact ⟨Nat.lt_succ_of_lt old.1, Nat.lt_succ_of_lt old.2⟩ }

def setPosition (fs : FileSystem) (fd : BitVec 32) (position : Nat) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some o => { fs with
    opens := fun other => if other = o then { fs.opens o with position } else fs.opens other
    descriptor_lt := by
      intro _ other e
      have valid := fs.descriptor_lt _ _ e
      split
      · next same => exact same ▸ valid
      · exact valid }

def setFile (fs : FileSystem) (id : FileId) (file : File) : FileSystem :=
  { fs with contents := fun other => if other = id then file else fs.contents other }

def consume (fs : FileSystem) (fd : BitVec 32) (n : Nat) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some o =>
    let d := fs.opens o
    match fs.contents d.file with
    | .pipe r w q => fs.setFile d.file (.pipe r w (q.drop n))
    | .stream unread written => fs.setFile d.file (.stream (unread.drop n) written)
    | .regular .. => fs.setPosition fd (d.position + n)

def put (fs : FileSystem) (fd : BitVec 32) (out : List (Fin 256)) : FileSystem :=
  match fs.descriptors fd with
  | none => fs
  | some o =>
    let d := fs.opens o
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
  | some o =>
    let d := fs.opens o
    match fs.contents d.file with
    | .stream .. => position = 0
    | .pipe .. => false
    | .regular bytes =>
        let target := (if whence = 0#32 then 0 else if whence = 1#32 then d.position else bytes.length) + offset
        whence ≤ 2#32 ∧ 0 ≤ target ∧ target < 2^63 ∧ target.toNat = position

def isRegular (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some o => (fs.contents (fs.opens o).file).isRegular
  | none => false

def openId (fs : FileSystem) (path : Path) (output : Bool) : Option FileId :=
  if output then some ((fs.names path).getD fs.nextId) else fs.names path

def openOutput (fs : FileSystem) (fd : BitVec 32) (path : Path) (append : Bool) : FileSystem :=
  let id := (fs.names path).getD fs.nextId
  { fs.openFile fd path .writeOnly append with
    names := fun p => if p = path then some id else fs.names p
    contents := fun i =>
      if i ≠ id then fs.contents i
      else if fs.names path = none then .regular []
      else if append then fs.contents id else (fs.contents id).truncate
    name_lt := by
      intro p i h
      split at h
      · cases h; simpa [openFile] using ((fs.openFile fd path).descriptor_lt fd fs.nextId (by simp [openFile])).2
      · exact Nat.lt_succ_of_lt (fs.name_lt _ _ h) }

def newPipe (fs : FileSystem) (reader writer : BitVec 32) : FileSystem :=
  { fs with
    nextId := fs.nextId + 2
    contents := fun id => if id = fs.nextId then .pipe reader writer [] else fs.contents id
    opens := fun o =>
      if o = fs.nextId then ⟨fs.nextId, 0, .readOnly, false⟩
      else if o = fs.nextId + 1 then ⟨fs.nextId, 0, .writeOnly, false⟩
      else fs.opens o
    descriptors := fun fd =>
      if fd = writer then some (fs.nextId + 1) else if fd = reader then some fs.nextId else fs.descriptors fd
    name_lt := fun _ _ h => Nat.lt_add_right 2 (fs.name_lt _ _ h)
    descriptor_lt := by
      intro fd o h
      split at h
      · cases h; simp
      · split at h
        · cases h; simp
        · have old := fs.descriptor_lt _ _ h
          simp only [Nat.ne_of_lt old.1, Nat.ne_of_lt (Nat.lt_succ_of_lt old.1), ↓reduceIte]
          exact ⟨Nat.lt_add_right 2 old.1, Nat.lt_add_right 2 old.2⟩ }

def distinctRegular (fs : FileSystem) (source target : BitVec 32) : Bool :=
  match fs.descriptors source, fs.descriptors target with
  | some src, some dst =>
    match fs.contents (fs.opens src).file, fs.contents (fs.opens dst).file with
    | .regular _, .regular _ => decide ((fs.opens src).file ≠ (fs.opens dst).file)
    | _, _ => false
  | _, _ => false

def isPipe (fs : FileSystem) (fd : BitVec 32) : Bool :=
  match fs.descriptors fd with
  | some o => match fs.contents (fs.opens o).file with
    | .pipe .. => true
    | _ => false
  | none => false

def readReady (fs : FileSystem) (fd : BitVec 32) (count : Nat) : Bool :=
  match fs.descriptors fd with
  | some o =>
    let d := fs.opens o
    match fs.contents d.file with
    | .pipe _ writer queued =>
      let writerClosed := (fs.descriptors writer).map (fun o => (fs.opens o).file) != some d.file
      count == 0 || d.access == .writeOnly || !queued.isEmpty || writerClosed
    | _ => true
  | none => true

def writeReady (fs : FileSystem) (fd : BitVec 32) (count : Nat) (splice : Bool := false) : Bool :=
  match fs.descriptors fd with
  | some o =>
    let d := fs.opens o
    match fs.contents d.file with
    | .pipe reader _ queued =>
      let pipeBuf := 4096
      let readerOpen := (fs.descriptors reader).map (fun o => (fs.opens o).file) == some d.file
      count == 0 || d.access == .readOnly || (queued.isEmpty && readerOpen && (splice || count ≤ pipeBuf))
    | _ => true
  | none => true

end FileSystem
end Rivet
