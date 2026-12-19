module
public import Rivet.Laws.Regions
public import X86User.Linux.Execve.Loaded
@[expose] public section
namespace Rivet

-- 4096-byte little-endian base-256 pages (one big Nat parses quadratically in Lean).
structure Exe where
  size : Nat
  pages : List Nat

def Exe.u8 (file : Exe) (offset : Nat) : Nat :=
  (file.pages.getD (offset / 4096) 0 >>> (8 * (offset % 4096))) % 256

def Exe.u16 (file : Exe) (offset : Nat) : Nat := file.u8 offset + 2^8 * file.u8 (offset + 1)

def Exe.u32 (file : Exe) (offset : Nat) : Nat := file.u16 offset + 2^16 * file.u16 (offset + 2)

def Exe.u64 (file : Exe) (offset : Nat) : Nat := file.u32 offset + 2^32 * file.u32 (offset + 4)

-- Permissions span mappedRegion (whole pages). The segment and its zero-filled tail occupy imageRegion.
structure Segment where
  vaddr : BitVec 64
  memsz : Nat
  offset : Nat
  filesz : Nat
  writable : Bool
  executable : Bool
  fits : vaddr.toNat / 4096 * 4096 + (vaddr.toNat % 4096 + memsz + 4095) / 4096 * 4096 ≤ 2^64 := by decide
  deriving DecidableEq

abbrev Segment.mapStart (segment : Segment) : BitVec 64 :=
  BitVec.ofNat 64 (segment.vaddr.toNat / 4096 * 4096)

abbrev Segment.mapSize (segment : Segment) : Nat :=
  (segment.vaddr.toNat % 4096 + segment.memsz + 4095) / 4096 * 4096

namespace Internal

theorem Segment.mapStart_toNat (segment : Segment) : segment.mapStart.toNat = segment.vaddr.toNat / 4096 * 4096 := by
  have := segment.vaddr.isLt
  simp only [Segment.mapStart, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

end Internal

abbrev Segment.mappedRegion (segment : Segment) : Region :=
  Internal.Region.root segment.mapStart segment.mapSize (by
    rw [Internal.Segment.mapStart_toNat]; exact segment.fits)

abbrev Segment.imageRegion (segment : Segment) : Region :=
  segment.mappedRegion.at segment.vaddr segment.memsz
    ⟨by simp only [Internal.Region.root_base, Internal.Segment.mapStart_toNat]; omega,
     by simp only [Internal.Region.root_base, Internal.Region.root_length, Internal.Segment.mapStart_toNat,
       Segment.mapSize]; omega⟩

def Segment.memory (segment : Segment) (file : Exe) : Memory := fun address =>
  let index := (address - segment.vaddr).toNat
  if Nat.blt index segment.filesz then Fin.ofNat 256 (file.u8 (segment.offset + index)) else 0

structure Layout where
  entry : BitVec 64
  segments : List Segment
  deriving DecidableEq

def Exe.toFile (file : Exe) : X86.User.File :=
  ⟨file.size, fun i => BitVec.ofNat 8 (file.u8 i)⟩

def Internal.Segment.ofElf (g : X86.User.Elf.Segment) : Option Segment :=
  let vaddr := BitVec.ofNat 64 g.addr
  if h : g.readable ∧ ¬(g.writable ∧ g.executable) ∧
      vaddr.toNat / 4096 * 4096 + (vaddr.toNat % 4096 + g.memSize + 4095) / 4096 * 4096 ≤ 2^64 then
    some ⟨vaddr, g.memSize, g.offset, g.fileSize, g.writable, g.executable, h.2.2⟩
  else none

def Exe.layout (file : Exe) : Option Layout := do
  let elf ← X86.User.Elf.parse file.toFile
  guard (elf.kind = .exec ∧ elf.interpreter = none)
  return ⟨BitVec.ofNat 64 elf.entry, ← elf.segments.mapM Internal.Segment.ofElf⟩

-- `AT_PHDR`: Linux <5.18 offsets `e_phoff` by the first `PT_LOAD`, Linux ≥5.18 by the `PT_LOAD` whose
-- file bytes hold it (else 0). Both agree when only the first does.
def Exe.programHeaderAddress (file : Exe) (layout : Layout) : Option (BitVec 64) :=
  let phoff := file.u64 32
  match layout.segments with
  | first :: rest =>
    if first.offset ≤ phoff ∧ phoff + 56 * file.u16 56 ≤ first.offset + first.filesz ∧
        rest.all (fun s => !(s.offset ≤ phoff ∧ phoff < s.offset + s.filesz)) then
      some (first.vaddr - BitVec.ofNat 64 first.offset + BitVec.ofNat 64 phoff)
    else none
  | [] => none

def Exe.code (file : Exe) (layout : Layout) : Code := fun address =>
  -- Region bounds are opaque to the decoder.
  let a := address.toNat
  match layout.segments.find? fun s =>
      s.executable && !s.writable && Nat.ble s.vaddr.toNat a && Nat.blt a (s.vaddr.toNat + s.memsz) with
  | some segment => some (segment.memory file address)
  | none => none

def Internal.Exe.byte (file : Exe) (layout : Layout) (address : BitVec 64) : Option (Fin 256) :=
  let a := address.toNat
  (layout.segments.find? fun s => Nat.ble s.vaddr.toNat a && Nat.blt a (s.vaddr.toNat + s.memsz)).map (·.memory file address)

end Rivet
