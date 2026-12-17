module
public import GnuCatImage
@[expose] public section
namespace GnuCat
open Rivet

def InputFile (path bytes : Path) (out : FileDescriptor) (fs : FileSystem) : Prop :=
  path ≠ [] ∧ path.head? ≠ some 45 ∧ path.length < 4096 ∧
  ∃ id, fs.names path = some id ∧ fs.contents id = .regular bytes ∧ id ≠ out.file

def Ready (stack : Region) (pathA pathB a b : Path) (out : FileDescriptor) (s : MachineState) : Prop :=
  stack.base + 65536 ≤ (s.registers .rsp).toNat ∧
  s.files.descriptors 1 = some out ∧ out.access = .writeOnly ∧
  ((∃ before, s.files.contents out.file = .stream [] before) ∨
    (out.position = 0 ∧ s.files.contents out.file = .regular [])) ∧
  (∃ err, s.files.descriptors 2 = some err ∧ err.file ≠ out.file ∧
    err.access = .writeOnly ∧ ∃ log, s.files.contents err.file = .stream [] log) ∧
  InputFile pathA a out s.files ∧ InputFile pathB b out s.files

def Outcome (a b : Path) (out : FileDescriptor) (s t : MachineState) : Prop :=
  ∃ sent, t.files.contents out.file = (s.files.contents out.file).put out.position sent ∧
    ((t.status = .exited 0 ∧ sent = a ++ b) ∨
     (t.status = .exited 1 ∧ ∃ x y, x <+: a ∧ y <+: b ∧ sent = x ++ y))

def Copies : Prop :=
  ∀ stack pathA pathB a b out,
    Block (Starts GnuCatImage.file GnuCatImage.layout [[99, 97, 116], pathA, pathB] [] stack) {
      requires := Ready stack pathA pathB a b out
      changes := fun _ _ => .all
      ensures := Outcome a b out }

end GnuCat
