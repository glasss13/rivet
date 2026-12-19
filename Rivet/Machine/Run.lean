module
public import Rivet.Machine.Program
import Rivet.Machine.Refinement
public import Rivet.Machine.Trace
public import Rivet.Laws.Files
import X86Proof.Proofs.Adequate
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux

abbrev V := View interface State
abbrev Events := List (Event interface)
abbrev Continue := Visible → V → Prop
abbrev Exit := Events → ExitStatus → Prop

def updateFiles (fs : FileSystem) (e : Event interface) :=
  fs.put 1#32 ((bytesWritten 1#64 e).map BitVec.toFin)

def writeReply (fs : FileSystem) (count r : U64) : Prop :=
  (isErrno r = false ∧ fs.writable 1#32 = true ∧ r ≤ count ∧ r ≤ 0x7ffff000#64 ∧
    (count = 0#64 ∨ r ≠ 0#64) ∧ (fs.isPipe 1#32 = true → r = count)) ∨
  (isErrno r = true ∧ syscallError r = true ∧ (fs.writable 1#32 = false → r = 0xfffffffffffffff7#64))

def accepts (fs : FileSystem) : Event interface → Prop
  | .reply _ (.syscall .write [.value fd, .input _, .value count] false) a =>
    fd = 1#64 → fs.writeReady 1#32 count.toNat → a.signal = none ∧ writeReply fs count a.result
  | _ => True

def _root_.Rivet.outputWorld (initial : FileSystem) : World interface FileSystem :=
  .ofReplies initial
    (fun fs i q a next => next = updateFiles fs (.reply i q a) ∧ accepts fs (.reply i q a))
    (fun _ => true)

theorem fileState {initial fs : FileSystem} {trace : Events}
    (path : (outputWorld initial).Reachable trace fs) :
    fs = trace.foldl updateFiles initial := by
  obtain ⟨_, first, start, steps⟩ := path
  change first = initial at start
  subst first
  induction steps with
  | start => rfl
  | silent _ step => cases step with | internal no => contradiction
  | event _ step ih =>
    cases step with
    | request | notice | sample =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,updateFiles,bytesWritten,
        List.map_nil,FileSystem.put_nil] at *
      all_goals first | exact ih | subst_vars; rfl
    | act no => contradiction
    | reply answer =>
      obtain ⟨rfl,_⟩ := answer
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

structure Context where
  config : UserConfig
  footprint : Footprint
  initial : FileSystem

def spec (exit : Exit) : TraceSpec interface := ⟨fun _ => True, exit, False⟩

variable (X : Context)

def Transition (a : Visible) (v : V) (Q : Continue) (E : Exit) : Prop :=
  ∀ σ (p : Program σ) x (endAt : Exit), (∀ b w, Q b w → p.After x b w) →
    (∀ t e, E t e → endAt t e) →
    p.Steps (fun _ _ _ => true) X.config X.footprint (outputWorld X.initial) (spec endAt) 0 x a v

inductive Run (post : Continue) (exit : Exit) : Visible → V → Prop
  | done {a v} (h : post a v) : Run post exit a v
  | step {a v} (Q : Continue) (now : Transition X a v Q exit)
      (next : ∀ b w, Q b w → Run post exit b w) : Run post exit a v

variable {X} {a : Visible} {v : V} {P Q : Continue} {E F : Exit}

theorem Run.bind (run : Run X P E a v) (live : ∀ b w, P b w → Run X Q F b w)
    (stopped : ∀ t e, E t e → F t e) : Run X Q F a v := by
  induction run with
  | done h => exact live _ _ h
  | step R now _ ih =>
    exact .step R (fun _ _ _ _ k endAt => now _ _ _ _ k fun t e h => endAt t e (stopped t e h)) ih

inductive Tree (X : Context) (exit : Exit) : Visible → V → Type
  | step {a : Visible} {v : V} (Q : Continue) (now : Transition X a v Q exit)
      (next : ∀ b w, Q b w → Tree X exit b w) : Tree X exit a v

def trees (X : Context) (E : Exit) : Program (Σ a v, Tree X E a v) where
  scope := .alone
  At x a v := x.1 = a ∧ x.2.1 = v
  Next | ⟨_, _, .step _ _ next⟩, y => ∃ b w q, y = ⟨b, w, next b w q⟩

theorem Tree.ends (p : Tree X E a v) : ((trees X E).plan 0).Ends ⟨a, v, p⟩ := by
  induction p with
  | step _ _ _ ih => exact .step fun _ ⟨_, _, _, e⟩ => e ▸ ih ..

theorem Run.total {u} {s : UserMachine interface State}
    (run : Run X (fun _ _ => False) E (visible u) v)
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, X.initial, []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config Scope.alone.linux (outputWorld X.initial) ⟨s, X.initial, []⟩ fun _ => E := by
  have built : Nonempty (Tree X E (visible u) v) := by
    clear alone idle
    generalize visible u = a at *
    induction run with
    | done h => contradiction
    | step R now _ ih => exact ⟨.step R now fun _ _ h => Classical.choice (ih _ _ h)⟩
  obtain ⟨p⟩ := built
  refine (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ (trees X E).scope.linux
    (outputWorld X.initial) (spec E) ((trees X E).plan 0) _ 0 ⟨_, _, p⟩ u v
    (Program.follows valid (.of_still (fun _ _ _ _ => id) fun _ _ => rfl) ?_) alone ready
    ⟨plain, idle, rfl, rfl⟩ trivial ⟨0, _, rfl, .start⟩).2.2 id p.ends
  rintro ⟨_, _, _, now, next⟩ _ _ ⟨rfl, rfl⟩
  exact now _ _ _ E (fun b w q => ⟨⟨b, w, next b w q⟩, ⟨_, _, _, rfl⟩, rfl, rfl⟩) (fun _ _ => id)

end Rivet.Internal
