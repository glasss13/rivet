module
public import Rivet.Loader.Initial
public import Rivet.Laws.Block
import X86User.Proofs.Load
import Rivet.Machine.Refinement
@[expose] public section
namespace Rivet
open X86 X86.User X86.User.Linux Internal

def Correct (file : Exe) (launch : Launch) (post : List (Fin 256) → BitVec 8 → Prop) : Prop :=
  ∀ h : Host, h.settings.valid →
    X86.User.Linux.Correct x86Isa h .any .alone outputWorld file launch
      (fun _ trace status => ∃ code, status = .exited code ∧ post (stdoutOf trace) code)

def Starts (file : Exe) (launch : Launch) (s : MachineState) : Prop :=
  ∃ (boot : Boot) (image : ProcessImage), image.Valid boot file launch ∧
    s = initialState image boot launch

private theorem parsedLayout {file : Exe} {layout : Layout} {elf : Elf}
    (parsed : file.layout = some layout) (found : Elf.parse file = some elf) :
    elf.kind = .exec ∧ elf.interpreter = none ∧
      layout = ⟨BitVec.ofNat 64 elf.entry, elf.segments⟩ := by
  simp only [Exe.layout, found] at parsed
  split at parsed
  · next h => exact ⟨h.1,h.2,(Option.some.inj parsed).symm⟩
  · contradiction

namespace Starts
variable {file : Exe} {launch : Launch} {s : MachineState} {layout : Layout}

theorem passes (start : Starts file launch s) {call} (allowed : launch.seccomp.Passes call) :
    s.kernel.passes call := by
  obtain ⟨_,_,_,rfl⟩ := start
  exact allowed

theorem inherited (start : Starts file launch s) {fd : Nat} (opened : fd ∈ launch.descriptors)
    (small : fd < 2^31 := by decide) : s.kernel.inherited fd := by
  obtain ⟨_,_,_,rfl⟩ := start
  exact ⟨opened,small⟩

theorem segment (start : Starts file launch s) (parsed : file.layout = some layout)
    {g : Segment} (member : g ∈ layout.segments)
    (p : BitVec 64) (inside : g.contains p.toNat) :
    s.kernel.access p = (if !g.readable then .protNone else if g.writable then .readWrite
      else if g.executable then .readExec else .readOnly) ∧
      s.memory p = (g.byte file p.toNat).toFin := by
  obtain ⟨_,_,l,rfl⟩ := start
  obtain ⟨kind,_,rfl⟩ := parsedLayout parsed l.parsed.2
  exact initialState.segment l member p inside (l.placed.2 kind)

theorem entry (start : Starts file launch s) (parsed : file.layout = some layout) :
    (file.code layout).at layout.entry s := by
  constructor
  · intro p b hit
    simp only [Exe.code,Option.map_eq_some_iff] at hit
    obtain ⟨g,found,rfl⟩ := hit
    have flags := List.find?_some found
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at flags
    obtain ⟨⟨⟨read,exec⟩,write⟩,inside⟩ := flags
    obtain ⟨access,byte⟩ := start.segment parsed (List.mem_of_find?_eq_some found) p inside
    simp [MachineState.code,access,byte,read,exec,write,Access.executable]
  obtain ⟨_,image,l,rfl⟩ := start
  obtain ⟨kind,static,rfl⟩ := parsedLayout parsed l.parsed.2
  change ExecutionStatus.running image.regs.rip = _
  rw [l.regs.rip,l.interpreter.static static]
  change ExecutionStatus.running (X86.Bits.ofNat 64 (image.program.base + image.program.elf.entry)) = _
  rw [l.placed.2 kind,Nat.zero_add]

end Starts

theorem Block.correct {entry : MachineState → Prop} {e : Effect} (block : Block entry e)
    {file : Exe} {launch : Launch} {layout : Layout} {post : List (Fin 256) → BitVec 8 → Prop}
    (parsed : file.layout = some layout) (valid : launch.valid)
    (beginning : ∀ s, Starts file launch s → entry s ∧ e.requires s)
    (endings : ∀ s t, s.stdout = [] → entry s → e.requires s → e.ensures s t →
      ∃ code, t.status = .exited code ∧ post t.stdout code) :
    Correct file launch post := by
  intro h good
  have loads : loadable file launch := by
    cases found : Elf.parse file with
    | none => simp [Exe.layout,found] at parsed
    | some elf => simp [loadable,found,(parsedLayout parsed found).2.1,valid]
  refine ⟨(startExists _ _ _ _ _ 1#64 () good loads (by decide) rfl).imp fun _ => And.left, ?_⟩
  rintro ⟨_,⟨⟩,_⟩ ⟨⟨image,l,rfl,wf⟩,_,⟨⟩⟩
  obtain ⟨ent,pre⟩ := beginning _ ⟨_,_,l,rfl⟩
  have r := (block _ ent pre).live (initialState.matches (config := h.config) l wf)
  have run := r.bind (Q := fun _ _ => False)
    (F := fun trace status => ∃ code, status = .exited code ∧ post (stdoutOf trace) code)
  refine Run.total (run ?_ ?_) image.pages.space.footprint_valid
    (ProcessImage.alone _ _) ProcessImage.ready l.regs.plain ProcessImage.plain
  · rintro b w ⟨t,mt,_,out⟩
    obtain ⟨_,eq,_⟩ := endings _ _ rfl ent pre out
    simp [mt.pc] at eq
  · rintro trace status ⟨t,code,rfl,stop,stdout,_,out⟩
    obtain ⟨_,eq,result⟩ := endings _ _ rfl ent pre out
    cases stop.symm.trans eq
    exact ⟨_,rfl,stdout ▸ result⟩

end Rivet
