module
public import GnuCatImage
@[expose] public section
namespace GnuCat
open Rivet

def Ready (stack : Region) (path bytes : Path) (out : FileDescriptor) (s : MachineState) : Prop :=
  stack.base + 65536 ≤ (s.registers .rsp).toNat ∧
  path ≠ [] ∧ path.head? ≠ some 45 ∧ path.length < 4096 ∧
  s.files.descriptors 1 = some out ∧ out.access = .writeOnly ∧
  ((∃ before, s.files.contents out.file = .stream [] before) ∨
    (out.position = 0 ∧ s.files.contents out.file = .regular [])) ∧
  (∃ err, s.files.descriptors 2 = some err ∧ err.file ≠ out.file ∧
    err.access = .writeOnly ∧ ∃ log, s.files.contents err.file = .stream [] log) ∧
  ∃ id, s.files.names path = some id ∧ s.files.contents id = .regular bytes ∧ id ≠ out.file

def Outcome (bytes : Path) (out : FileDescriptor) (s t : MachineState) : Prop :=
  ∃ sent, t.files.contents out.file = (s.files.contents out.file).put out.position sent ∧
    ((t.status = .exited 0 ∧ sent = bytes) ∨ (t.status = .exited 1 ∧ sent <+: bytes))

def Copies : Prop :=
  ∀ stack path bytes out, Block (Starts GnuCatImage.file GnuCatImage.layout [[99, 97, 116], path] [] stack) {
    requires := Ready stack path bytes out
    changes := fun _ _ => .all
    ensures := Outcome bytes out }

end GnuCat
