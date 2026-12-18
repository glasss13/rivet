module
public import Base64Image
@[expose] public section
namespace Base64Proof
open Rivet

abbrev Bytes := List (Fin 256)

def digit (n : Nat) : Fin 256 :=
  Fin.ofNat 256 (if n < 26 then 65 + n else if n < 52 then 97 + (n - 26)
    else if n < 62 then 48 + (n - 52) else if n = 62 then 43 else 47)

def encode : Bytes → Bytes
  | [] => []
  | [a] => [digit (a.val / 4), digit (a.val % 4 * 16), 61, 61]
  | [a,b] => [digit (a.val / 4), digit (a.val % 4 * 16 + b.val / 16),
      digit (b.val % 16 * 4), 61]
  | a :: b :: c :: rest =>
      digit (a.val / 4) :: digit (a.val % 4 * 16 + b.val / 16) ::
      digit (b.val % 16 * 4 + c.val / 64) :: digit (c.val % 64) :: encode rest

def wrap (column : Nat) : Bytes → Bytes
  | [] => if column = 0 then [] else [10]
  | x :: xs => if column = 75 then x :: 10 :: wrap 0 xs else x :: wrap (column + 1) xs

def encoded (input : Bytes) : Bytes := wrap 0 (encode input)

def Ready (stack : Region) (input prior : Bytes) (out : FileDescriptor) (s : MachineState) : Prop :=
  stack.base + 65536 ≤ (s.registers .rsp).toNat ∧
  s.files.descriptors 1 = some out ∧ out.access = .writeOnly ∧
  s.files.contents out.file = .stream [] prior ∧
  ∃ src err log, s.files.descriptors 0 = some src ∧ src.access = .readOnly ∧
    s.files.contents src.file = .stream input [] ∧ s.files.descriptors 2 = some err ∧
    err.access = .writeOnly ∧ s.files.contents err.file = .stream [] log ∧
    src.file ≠ out.file ∧ err.file ≠ out.file ∧ err.file ≠ src.file

def Success (input prior : Bytes) (out : FileDescriptor) (t : MachineState) : Prop :=
  t.status = .exited 0 ∧ t.files.contents out.file = .stream [] (prior ++ encoded input)

def Outcome (input prior : Bytes) (out : FileDescriptor) (t : MachineState) : Prop :=
  Success input prior out t ∨
    (t.status = .exited 1 ∧ ∃ consumed sent, consumed <+: input ∧ sent <+: encoded consumed ∧
      t.files.contents out.file = .stream [] (prior ++ sent))

def FailedCall (t : MachineState) : Prop :=
  syscallError (t.registers .rax) = true ∧
    ∃ pc ∈ [0x40b1db, 0x40b287, 0x41035b, 0x4103a2, 0x41049f, 0x4102ff], t.status = .running pc

def Run (post : Bytes → Bytes → FileDescriptor → MachineState → Prop) : Prop :=
  ∀ stack input prior out,
    Block (Starts Base64Image.file Base64Image.layout [[98,97,115,101,54,52]] [] stack) {
      requires := Ready stack input prior out
      changes := fun _ _ => .all
      ensures := fun _ => post input prior out }

def Encodes : Prop :=
  Run Outcome ∧ Run (fun input prior out t => Success input prior out t ∨ FailedCall t)

end Base64Proof
