module
public import Rivet
@[expose] public section
namespace Retry
open Rivet X86.User.Linux
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def bytes : List X86.Byte := [
  0x48,0xc7,0xc0,1,0,0,0,
  0x48,0xc7,0xc7,1,0,0,0,
  0x48,0xc7,0xc6,0x11,0x01,0x40,0,
  0x48,0xc7,0xc2,2,0,0,0,
  0x0f,0x05,
  0x48,0xff,0xc8,
  0x78,46,
  0x75,28,
  0x48,0xc7,0xc0,1,0,0,0,
  0x48,0xc7,0xc6,0x12,0x01,0x40,0,
  0x48,0xc7,0xc2,1,0,0,0,
  0x0f,0x05,
  0x48,0xff,0xc8,
  0x78,16,
  0x48,0xc7,0xc0,231,0,0,0,
  0x48,0xc7,0xc7,0,0,0,0,
  0x0f,0x05,
  0x48,0xc7,0xc0,231,0,0,0,
  0x48,0xc7,0xc7,4,0,0,0,
  0x0f,0x05,
  65,66]

def code := Code.ofBytes 0x4000b0 (bytes.map BitVec.toFin)

def buffer := Rivet.Internal.Region.root 0x400111 2 (by decide)

abbrev task : Effect where
  requires s := s.kernel.passes .write ∧ s.kernel.passes .exit_group ∧ s.kernel.inherited 1 ∧
    s.kernel.Readable buffer ∧
    buffer.Has 0x400111 2 ∧ buffer.Has 0x400112 1 ∧
    readSlice s.memory 0x400111#64 2 = [65,66] ∧ readSlice s.memory 0x400112#64 1 = [66]
  changes _ _ := {registers := [.rax,.rdi,.rsi,.rdx,.rcx,.r11],files := true}
  ensures s t := (t.status = .exited 0 ∧ (t.files = s.files.put 1#32 [65,66] ∨
    t.files = (s.files.put 1#32 [65]).put 1#32 [66])) ∨
    (t.status = .exited 4 ∧ (t.files = s.files ∨ t.files = s.files.put 1#32 [65]))

theorem sign {r : BitVec 64} {n : Nat} (bound : n ≤ 2)
    (path : isErrno r = true ∨ 0 < r.toNat ∧ r.toNat ≤ n) :
    (X86.Bits.msb (r - 1#64) = true ↔ isErrno r = true) ∧
    (¬ X86.Bits.msb (r - 1#64) = true → 0 < r.toNat ∧ r.toNat ≤ n) := by
  change _ ∧ (¬ (r - 1#64).msb = true → _)
  simp only [X86.Bits.msb, X86.Bits.bit, ← BitVec.msb_eq_getLsbD_last,
    BitVec.msb_eq_decide, decide_eq_true_iff, isErrno, X86.leb_iff, X86.Bits.toNat,
    MAX_ERRNO] at *
  bv_omega

theorem retry : Block (code.at 0x4000b0) task := by
  intro s entry pre
  obtain ⟨writes,exits,fd,readable,readBoth,readLast,both,last⟩ := pre
  rivet_step to 0x4000cc
  rivet_step as first
  rename_i _ _ r
  have result := sign (r := r) (n := 2) (by decide) rivet_fact_path
  rivet_step
  rivet_step if neg
  · rivet_step to 0x40010f
    rivet_step as out
    exact Block.done (.inr ⟨by rivet_known,.inl (by
      simp [out_files, result.1.mp neg, Internal.FileSystem.put_nil])⟩)
  · have good := result.2 neg
    rivet_step if more
    · have two : r = 2#64 := by bv_omega
      rivet_step to 0x4000ff
      rivet_step as out
      exact Block.done (.inl ⟨by rivet_known,.inl (by rw [out_files,two]; rfl)⟩)
    · have one : r = 1#64 := by bv_omega
      rivet_step to 0x4000ea
      rivet_step as second
      rename_i _ _ q
      have result' := sign (r := q) (n := 1) (by decide) rivet_fact_path
      rivet_step
      rivet_step if failed
      · rivet_step to 0x40010f
        rivet_step as out
        exact Block.done (.inr ⟨by rivet_known,.inr (by
          rw [out_files,one]
          simp only [result'.1.mp failed, Bool.true_eq_false,ite_false,Internal.FileSystem.put_nil]
          rfl)⟩)
      · have positive := result'.2 failed
        have single : q = 1#64 := by bv_omega
        rivet_step to 0x4000ff
        rivet_step as out
        exact Block.done (.inl ⟨by rivet_known,.inr (by rw [out_files,one,single]; rfl)⟩)

def header : List X86.Byte :=
  [127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,
   2,0,62,0,1,0,0,0,176,0,64,0,0,0,0,0,
   64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
   1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
   0,0,64,0,0,0,0,0,0,0,64,0,0,0,0,0,
   19,1,0,0,0,0,0,0,19,1,0,0,0,0,0,0,
   0,16,0,0,0,0,0,0] ++ List.replicate 56 0

def file := X86.User.File.ofList (header ++ bytes)

open X86.User

def segment : Elf.Segment := ⟨0x400000,275,0,275,true,false,true⟩
def parsed : Elf := ⟨.exec,0x4000b0,[segment],[],[4096],0x400040,1,false,none⟩

theorem parse : Elf.parse file = some parsed := by decide +kernel

theorem contents : ∀ k : Fin 99,
    segment.byte file (0x4000b0 + k.val) = bytes[k.val]?.getD 0#8 := by decide +kernel

theorem loaded {image : ProcessImage} {boot : Boot} {launch : Launch} (fs : FileSystem)
    (writes : launch.seccomp.Passes .write) (exits : launch.seccomp.Passes .exit_group)
    (stdout : 1 ∈ launch.descriptors) (l : image.Valid boot file launch) :
    let s := initialState image boot launch fs
    code.at 0x4000b0 s ∧ task.requires s := by
  intro s
  have elf := Option.some.inj (l.parsed.2.symm.trans parse)
  have fixed := l.placed.2 (by rw [elf]; rfl)
  have static := l.interpreter.static (by rw [elf]; rfl)
  have atByte (p : BitVec 64) (h : 0x4000b0 ≤ p.toNat) (u : p.toNat < 0x400113) :
      s.kernel.access p = .readExec ∧ s.memory p = (bytes[p.toNat - 0x4000b0]?.getD 0#8).toFin := by
    have inside : segment.contains p.toNat := by
      change (decide (0x400000 ≤ p.toNat) && decide (p.toNat < 0x401000)) = true
      simp only [Bool.and_eq_true,decide_eq_true_iff]; omega
    obtain ⟨perm,val⟩ := initialState.segment l fs (g := segment) (by rw [elf]; exact .head _) p inside fixed
    refine ⟨perm,val.trans ?_⟩
    have off : p.toNat - 0x4000b0 < 99 := by omega
    have law := contents ⟨p.toNat - 0x4000b0,off⟩
    dsimp only at law
    rw [Nat.add_sub_of_le h] at law
    exact congrArg BitVec.toFin law
  have a := atByte 0x400111 (by decide) (by decide)
  have b := atByte 0x400112 (by decide) (by decide)
  refine ⟨⟨?_,?_⟩,writes,exits,⟨stdout,by decide⟩,?_,Internal.Region.root_has ..,?_,?_,?_⟩
  · intro p byte eq
    unfold code Code.ofBytes at eq
    split at eq
    next low =>
      rw [List.getElem?_map] at eq
      obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp eq
      have lim := (List.getElem?_eq_some_iff.mp found).choose
      change p.toNat - 0x4000b0 < 99 at lim
      change bytes[p.toNat - 0x4000b0]? = some x at found
      obtain ⟨perm,val⟩ := atByte p low (by change 0x4000b0 ≤ p.toNat at low; omega)
      change s.code p = _
      rw [MachineState.code,perm,val,found]; rfl
    next => contradiction
  · change ExecutionStatus.running image.regs.rip = _
    rw [l.regs.rip,static]
    change ExecutionStatus.running (X86.Bits.ofNat 64 (image.program.base + image.program.elf.entry)) = _
    rw [fixed,elf]; rfl
  · intro p hp
    simp only [Region.Contains,buffer,Internal.Region.root_base,Internal.Region.root_length] at hp
    change 0x400111 ≤ p.toNat ∧ p.toNat < 0x400111 + 2 at hp
    change (s.kernel.access p).readable = true
    rw [(atByte p (by omega) (by omega)).1]; rfl
  · constructor <;> simp only [buffer,Internal.Region.root_base,Internal.Region.root_length] <;> decide
  · change [s.memory 0x400111,s.memory 0x400112] = _
    rw [a.2,b.2]; rfl
  · change [s.memory 0x400112] = _
    rw [b.2]; rfl

theorem correct (h : Host) (launch : Launch) (good : h.settings.valid) (valid : launch.valid)
    (writes : launch.seccomp.Passes .write) (exits : launch.seccomp.Passes .exit_group)
    (stdout : 1 ∈ launch.descriptors) (fs : FileSystem) (d : FileDescriptor)
    (desc : fs.descriptors 1#32 = some d) (input output : Rivet.Path)
    (stream : fs.contents d.file = .stream input output) :
    Correct X86.x86Isa h .any .alone (Rivet.Internal.world fs) file launch
      (fun t _ status => ∃ c, status = .exited c ∧
        ((c = 0 ∧ t.contents d.file = .stream input (output ++ [65,66])) ∨
        (c = 4 ∧ (t.contents d.file = .stream input output ∨
          t.contents d.file = .stream input (output ++ [65]))))) := by
  have ok : loadable file launch := by rw [loadable,parse,valid]; rfl
  refine retry.correct good ok (fun _ => loaded fs writes exits stdout) ?_
  intro s t files entry pre outcome
  rcases outcome with ⟨status,full|short⟩|⟨status,empty|part⟩
  · exact ⟨0,status,.inl ⟨rfl,by simp [full,files,FileSystem.put,desc,stream,FileSystem.setFile,File.put]⟩⟩
  · exact ⟨0,status,.inl ⟨rfl,by simp [short,files,FileSystem.put,desc,stream,FileSystem.setFile,File.put,List.append_assoc]⟩⟩
  · exact ⟨4,status,.inr ⟨rfl,.inl (by rw [empty,files,stream])⟩⟩
  · exact ⟨4,status,.inr ⟨rfl,.inr (by simp [part,files,FileSystem.put,desc,stream,FileSystem.setFile,File.put])⟩⟩
end Retry
