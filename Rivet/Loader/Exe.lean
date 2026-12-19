module
public import Rivet.Machine.State
public import X86User.Linux.Execve.Loaded
@[expose] public section
namespace Rivet

abbrev Exe := X86.User.File
abbrev Segment := X86.User.Elf.Segment
abbrev Launch := X86.User.Linux.Launch

def Exe.ofPages (size : Nat) (pages : List Nat) : Exe :=
  ⟨size, fun i => BitVec.ofNat 8 (pages.getD (i / 4096) 0 >>> (8 * (i % 4096)))⟩

structure Layout where
  entry : BitVec 64
  segments : List Segment
  deriving DecidableEq

def Exe.layout (file : Exe) : Option Layout :=
  match X86.User.Elf.parse file with
  | none => none
  | some elf =>
    if elf.kind = .exec ∧ elf.interpreter = none then
      some ⟨BitVec.ofNat 64 elf.entry, elf.segments⟩
    else none

def Exe.code (file : Exe) (layout : Layout) : Code := fun p =>
  (layout.segments.find? fun g =>
    g.readable && g.executable && !g.writable && g.contains p.toNat).map
      (fun g => (g.byte file p.toNat).toFin)

end Rivet
