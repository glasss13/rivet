module
public import Rivet.Loader.Initial
public import Rivet.Laws.Block
public import X86User.Correct
import X86User.Proofs.Load
import Rivet.Machine.Refinement
@[expose] public section
namespace Rivet
open X86 X86.User X86.User.Linux Internal

theorem Internal.filesAfter {initial : FileSystem} {h : UserConfig} {K : X86.User.Kernel interface State}
    {start t : Closed interface State FileSystem}
    (init : start.world = initial) (trace : start.trace = [])
    (path : Reachable x86Isa h K (outputWorld initial) start t) :
    t.world = t.trace.foldl updateFiles initial := by
  induction path with
  | start => rw [init, trace]; rfl
  | step _ step ih =>
    cases step with
    | ofMachine => exact ih
    | ofWorld _ w =>
      cases w with
      | internal no => contradiction
    | sync _ w =>
      cases w with
      | request | notice | sample =>
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,updateFiles,bytesWritten,
          List.map_nil,Internal.FileSystem.put_nil] at *
        all_goals first | exact ih | subst_vars; exact ih
      | act no => contradiction
      | reply answer =>
        obtain ⟨rfl,_⟩ := answer
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

theorem Block.correct {entry : MachineState → Prop} {e : Effect} (block : Block entry e)
    {h : Host} {f : X86.User.File} {launch : Launch} {initial : FileSystem}
    {post : FileSystem → BitVec 8 → Prop} (good : h.settings.valid) (loads : loadable f launch)
    (beginning : ∀ image : ProcessImage, image.Valid h.boot f launch →
      let s := initialState image h.boot launch initial
      entry s ∧ e.requires s)
    (endings : ∀ s t, s.files = initial → entry s → e.requires s → e.ensures s t →
      ∃ code, t.status = .exited code ∧ post t.files code) :
    Correct x86Isa h .any .alone (outputWorld initial) f launch
      (fun fs _ status => ∃ code, status = .exited code ∧ post fs code) := by
  refine ⟨(startExists _ _ _ _ _ 1#64 initial good loads (by decide) rfl).imp fun _ => And.left, ?_⟩
  rintro ⟨_,w,_⟩ ⟨⟨image,l,rfl,wf⟩,init,⟨⟩⟩
  change w = initial at init
  subst w
  obtain ⟨ent,pre⟩ := beginning image l
  have r := (block _ ent pre).live (initialState.matches (config := h.config) l wf)
  have run := r.bind (Q := fun _ _ => False)
    (F := fun trace status => ∃ code, status = .exited code ∧
      post (trace.foldl updateFiles initial) code)
  have total := Run.total (run ?_ ?_) image.pages.space.footprint_valid
    (ProcessImage.alone _ _) ProcessImage.ready l.regs.plain ProcessImage.plain
  · exact ⟨⟨total.1.1, fun t status path ended =>
      (filesAfter (start := ⟨image.machine h.boot launch,initial,[]⟩) (initial := initial) rfl rfl path).symm ▸ total.1.2 t status path ended⟩,total.2⟩
  · rintro b w ⟨t,mt,_,out⟩
    obtain ⟨_,eq,_⟩ := endings _ _ rfl ent pre out
    simp [mt.pc] at eq
  · rintro trace status ⟨t,code,rfl,stop,files,_,out⟩
    obtain ⟨_,eq,result⟩ := endings _ _ rfl ent pre out
    cases stop.symm.trans eq
    exact ⟨_,rfl,files ▸ result⟩

end Rivet
