module
public import Rivet.Interpreter.Syntax
-- Memory, byte encodings, permission checks, and what the kernel keeps for the process.
@[expose] public section
namespace Rivet

abbrev Memory := BitVec 64 → Fin 256

def Memory.storeBytes (memory : Memory) (base : BitVec 64) (length : Nat) (bytes : Memory) : Memory :=
  fun address =>
    if base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + length then bytes address else memory address

@[no_expose, irreducible] def littleEndianAt (value : BitVec n) (address : BitVec 64) : Memory :=
  fun other => ⟨(value.toNat / 256^(other - address).toNat) % 256, Nat.mod_lt _ (by decide)⟩

@[no_expose, irreducible] def readBytes (memory : Memory) (address : BitVec 64) (size : Nat) : BitVec (8 * size) :=
  BitVec.ofNat (8 * size) ((List.range size).foldr
    (fun offset value => (memory (address + BitVec.ofNat 64 offset)).val + 256 * value) 0)

def readSlice (memory : Memory) (base : BitVec 64) (length : Nat) : List (Fin 256) :=
  (List.range length).map fun offset => memory (base + BitVec.ofNat 64 offset)

-- `bytes` in order from `base`; past them, what `rest` holds.
def bytesAt (bytes : List (Fin 256)) (base : BitVec 64) (rest : Memory) : Memory :=
  fun address => bytes[(address - base).toNat]?.getD (rest address)

-- Array-backed form of `bytesAt` so `stepOp` converts once per `read`, not per address lookup.
def Internal.arrayAt (bytes : Array (Fin 256)) (base : BitVec 64) (rest : Memory) : Memory :=
  fun address => bytes[(address - base).toNat]?.getD (rest address)

inductive Access where
  | unmapped
  | protNone
  | readOnly
  | readExec
  | readWrite
  deriving DecidableEq

-- The protections `PROT_NONE`, `PROT_READ` and `PROT_READ | PROT_WRITE`; Rivet maps no others.
def Access.ofProtection (protection : BitVec 64) : Option Access :=
  if protection == 0#64 then some .protNone
  else if protection == 1#64 then some .readOnly
  else if protection == 3#64 then some .readWrite
  else none

def Access.mapped : Access → Bool
  | .unmapped => false
  | _ => true

def Access.readable : Access → Bool
  | .readOnly | .readExec | .readWrite => true
  | _ => false

def Access.writable : Access → Bool
  | .readWrite => true
  | _ => false

def Access.executable : Access → Bool
  | .readExec => true
  | _ => false

-- What Linux keeps for the process: each address's access, the program break, which `brk` moves
-- and never below where it started, and the thread id.
structure Kernel where
  access : BitVec 64 → Access
  breakStart : BitVec 64 := 0#64
  programBreak : BitVec 64 := 0#64
  tid : BitVec 64 := 1#64

def Kernel.setAccess (kernel : Kernel) (base : BitVec 64) (length : Nat) (access : Access) : Kernel :=
  { kernel with access := fun address =>
      if base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + length then access
      else kernel.access address }

def Kernel.setBreak (kernel : Kernel) (target : BitVec 64) : Kernel :=
  { kernel with programBreak := target }

private def allPermitted (kernel : Kernel) (test : Access → Bool) (base : BitVec 64) : Nat → Nat → Bool
  | _, 0 => true
  | offset, remaining + 1 =>
    test (kernel.access (base + BitVec.ofNat 64 offset)) && allPermitted kernel test base (offset + 1) remaining

-- An access that would wrap past 2^64 is never permitted.
@[no_expose, irreducible] def permits (kernel : Kernel) (test : Access → Bool) (base : BitVec 64) (length : Nat) : Bool :=
  base.toNat + length ≤ 2^64 && allPermitted kernel test base 0 length

-- A region does not wrap: a mapping that crossed 2^64 would be two regions. Made only by
-- `Internal.Region.root` and `Region.part`.
structure Region where
  private mk ::
  base : Nat
  length : Nat
  fits : base + length ≤ 2^64 := by decide

def Region.Contains (region : Region) (address : BitVec 64) : Prop :=
  region.base ≤ address.toNat ∧ address.toNat < region.base + region.length

instance (region : Region) (address : BitVec 64) : Decidable (region.Contains address) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- `length` bytes from `start`. Closed, as `Region.part` is: what it is, is only its laws
-- (`Internal.Region.root_base` and the others), so nothing computes a region's base. Internal: only
-- the loader and the kernel know that bytes stand alone, so proofs take regions from `Starts`, a
-- segment, `mmap` or `brk`, and cut them with `Region.part`.
@[no_expose] def Internal.Region.root (start : BitVec 64) (length : Nat)
    (fits : start.toNat + length ≤ 2^64 := by decide) : Region :=
  { base := start.toNat, length, fits }

-- `length` bytes of the region from `offset`.
@[no_expose] def Region.part (r : Region) (offset length : Nat)
    (inside : offset + length ≤ r.length := by simp only [rivet]) : Region :=
  { base := r.base + offset, length, fits := by have := r.fits; omega }

end Rivet
