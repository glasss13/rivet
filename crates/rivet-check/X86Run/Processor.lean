-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Chip
import X86User.Machine.UserConfig
-- Adapted to take the native CPUID trace as input.
namespace X86.User.Runner
open Decode Insn

/-- The last two say that string instructions are fast, which they are not here. -/
def hiddenFeatures (amx : Bool) : List Feature :=
  retiredFeatures ++ Feature.unknown ++ (if amx then [] else .amxTile :: Feature.amxProducts) ++
    [.rtm, .rtmAlwaysAborts, .cetSs, .pku, ⟨7, 0, .ebx, 9⟩, ⟨7, 0, .edx, 4⟩]

/-- Clears the numbers of the processor that happened to answer. -/
def clearApicIds (x : CpuidResult) : (leaf : Nat) → CpuidResult
  | 1 => { x with ebx := x.ebx &&& 0xFFFFFF }
  | 0xB | 0x1F | 0x80000026 => { x with edx := 0 }
  | 0x8000001E => { x with eax := 0, ebx := x.ebx &&& ~~~0xFF, ecx := x.ecx &&& ~~~0xFF }
  | _ => x

abbrev Leaves := (leaf subleaf : Nat) → CpuidResult

def processor (rows : Array (Array Nat)) : Leaves :=
  let base := min 256 (rows[0]![0]! + 1)
  fun leaf subleaf =>
    let page := if leaf < 0x80000000 then leaf else base + leaf - 0x80000000
    let row := rows.getD (33 * page + min subleaf 32) #[0,0,0,0]
    let part i := BitVec.ofNat 32 row[i]!
    let hidden := (hiddenFeatures false).filter fun f =>
      f.leaf == leaf && f.subleaf == subleafFor leaf subleaf
    hidden.foldl (·.without ·) (clearApicIds ⟨part 0, part 1, part 2, part 3⟩ leaf)

def unlisted (cpu : CpuModel) : List Feature :=
  if !cpu.reports .hypervisor then []
  else if cpu.vendor == .amd then [.bmi1, .x87PointersZeroed]
  else if cpu.reports .avx512f then [.bmi1, .x87DataOnException, .x87NoSelectors]
  else [.bmi1]

def cpuOf (leaves : Leaves) : CpuModel :=
  let cpuid : Leaves := fun leaf subleaf =>
    if leaf ≤ (leaves (leaf / 2 ^ 30 * 2 ^ 30) 0).eax.toNat then leaves leaf subleaf
    else ⟨0, 0, 0, 0⟩
  let vendor := if (leaves 0 0).ebx == Vendor.amd.signature then Vendor.amd else .intel
  let cpu : CpuModel := ⟨vendor, cpuid, fun _ _ _ => 0, fun _ => true, fun _ => false, .absent⟩
  { cpu with
    features f := cpu.reports f || (unlisted cpu).contains f
    result f n xs := (cpu.evidence.knownResult f n xs).getD 0 }

def hasTiles (cpu : CpuModel) : Bool :=
  [.xfd, .amxTile].all cpu.has && cpu.disableable.bit 18 && cpu.userComponents.field 17 2 == 3

def hostOf (cpu : CpuModel) : UserConfig where
  lastCore := 0
  cfg :=
    { cpu _ := cpu, topology := ⟨fun _ => 0, fun _ => 0⟩, msrScope _ := none
      ramPage page := page < 2 ^ 20, profile := cpu.profile .manual }
  osxsave := cpu.has .xsave
  rdtsc := true
  fsgsbase := cpu.has .fsgsbase
  busLockDetect := false
  la57 := false
  lass := false
  linuxGdt := true
  xcr0 :=
    { x87 := true, sse := true, avx := cpu.has .avx, bndregs := false, bndcsr := false
      opmask := cpu.has .avx512f, zmmHi256 := cpu.has .avx512f, hi16Zmm := cpu.has .avx512f
      pkru := false, tilecfg := hasTiles cpu, tiledata := hasTiles cpu, apx := cpu.has .apx }
  fixedMsr _ := none

def supported (cpu : CpuModel) : Bool :=
  let x := (hostOf cpu).xcr0
  cpu.covered && cpu.physBits ≤ 52 && requiredFeatures.all cpu.has && cpu.saveAreaFits
    && (!cpu.has .xsave || (x.consistent && x.sse && Bits.subsetOf x.toBits cpu.userComponents))
    && XsaveFormat.standard.extent cpu (x.toBits &&& ~~~tileDataOnly) ≤ᵇ tileConfigEnd

end X86.User.Runner
