module
public import GnuCatImage
@[expose] public section
namespace GnuCat
open Rivet

def InputFile (path bytes : Path) (out : FileDescriptor) (fs : FileSystem) : Prop :=
  path ≠ [] ∧ path.head? ≠ some 45 ∧ path.length < 4096 ∧
  ∃ id, fs.names path = some id ∧ fs.contents id = .regular bytes ∧ id ≠ out.file

def Ready (stack : Region) (inputs : List (Path × Path)) (out : FileDescriptor) (s : MachineState) : Prop :=
  stack.base + 65536 ≤ (s.registers .rsp).toNat ∧
  s.files.descriptors 1 = some out ∧ out.access = .writeOnly ∧
  ((∃ before, s.files.contents out.file = .stream [] before) ∨
    (out.position = 0 ∧ s.files.contents out.file = .regular [])) ∧
  (∃ err, s.files.descriptors 2 = some err ∧ err.file ≠ out.file ∧
    err.access = .writeOnly ∧ ∃ log, s.files.contents err.file = .stream [] log) ∧
  inputs ≠ [] ∧ ∀ input ∈ inputs, InputFile input.1 input.2 out s.files

def Prefixes : List Path → Path → Prop
  | [], sent => sent = []
  | file :: files, sent => ∃ part rest, part <+: file ∧ Prefixes files rest ∧ sent = part ++ rest

def Outcome (files : List Path) (out : FileDescriptor) (s t : MachineState) : Prop :=
  ∃ sent, t.files.contents out.file = (s.files.contents out.file).put out.position sent ∧
    ((t.status = .exited 0 ∧ sent = files.flatten) ∨
     (t.status = .exited 1 ∧ Prefixes files sent))

def Copies : Prop :=
  ∀ stack (inputs : List (Path × Path)) out,
    Block (Starts GnuCatImage.file GnuCatImage.layout ([99, 97, 116] :: inputs.map Prod.fst) [] stack) {
      requires := Ready stack inputs out
      changes := fun _ _ => .all
      ensures := Outcome (inputs.map Prod.snd) out }

end GnuCat
