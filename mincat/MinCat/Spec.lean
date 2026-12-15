module
public import MinCatImage
@[expose] public section
namespace MinCat
open Rivet

-- The input may be absent. A present input is a regular file distinct from stdout.
def Input (fs : FileSystem) (path : Path) (out : FileDescriptor) (bytes : List (Fin 256)) : Prop :=
  ∃ id, fs.names path = some id ∧ id ≠ out.file ∧ fs.contents id = .regular bytes

def Ready (args : List Path) (stack : Region) (out : FileDescriptor) (s : MachineState) : Prop :=
  stack.base + 16384 ≤ (s.registers .rsp).toNat ∧
  s.files.descriptors 1 = some out ∧ s.files.writable 1 = true ∧
  match args with
  | [_, path] => s.files.names path = none ∨ ∃ bytes, Input s.files path out bytes
  | _ => True

-- Observe the original stdout file and its descriptor. Regular files advance from
-- their initial position. Streams append to their existing output.
def Delivered (s t : MachineState) (out : FileDescriptor) (sent : List (Fin 256)) : Prop :=
  let original := s.files.contents out.file
  t.files.contents out.file = original.put out.position sent ∧
  t.files.descriptors 1 = some (match original with
    | .regular _ => { out with position := out.position + sent.length }
    | .stream .. => out)

-- At the instruction immediately following a call in main, musl has returned -1.
-- Every continuation must then exit with the designated code and the same output.
def Failed (s t : MachineState) (out : FileDescriptor) (sent : List (Fin 256))
    (pc : BitVec 64) (code : BitVec 8) : Prop :=
  t.status = .running pc ∧ t.registers .rax = -1#64 ∧ Delivered s t out sent ∧
  Block (fun u => u = t) {
    changes := fun _ _ => .all
    ensures := fun _ final => final.status = .exited code ∧ Delivered s final out sent }

def Outcome (args : List Path) (out : FileDescriptor) (s t : MachineState) : Prop :=
  match args with
  | [_, path] =>
    Failed s t out [] 0x40107c 2 ∨  -- open
    ∃ bytes, Input s.files path out bytes ∧
      ((t.status = .exited 0 ∧ Delivered s t out bytes) ∨
       ∃ sent, sent <+: bytes ∧
         (Failed s t out sent 0x401095 3 ∨  -- read
          (sent.length < bytes.length ∧ Failed s t out sent 0x4010c7 4)))  -- write
  | _ => t.status = .exited 1 ∧ Delivered s t out []

def Copies : Prop :=
  ∀ args env stack out, Block (Starts MinCatImage.file MinCatImage.layout args env stack) {
    requires := Ready args stack out
    changes := fun _ _ => .all
    ensures := Outcome args out }

end MinCat
