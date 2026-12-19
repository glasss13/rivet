module
public import Rivet.Machine.Program
import Rivet.Machine.Refinement
public import Rivet.Machine.Calls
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
  match e with
  | .reply _ (.syscall .read [.value fd, .output _, .value _] false) a =>
    if !isErrno a.result then fs.consume (fd.setWidth 32) a.result.toNat else fs
  | .reply _ (.syscall .write [.value fd, .input bytes, .value _] false) a =>
    fs.put (fd.setWidth 32) ((if !isErrno a.result then bytes.take a.result.toNat else []).map BitVec.toFin)
  | .reply _ (.syscall .lseek [.value fd, .value _, .value _] false) a =>
    if !isErrno a.result then fs.setPosition (fd.setWidth 32) a.result.toNat else fs
  | _ => fs

def writeReply (fs : FileSystem) (fd : BitVec 32) (count r : U64) : Prop :=
  (isErrno r = false ∧ fs.writable fd = true ∧ r ≤ count ∧ r ≤ 0x7ffff000#64 ∧
    (count = 0#64 ∨ r ≠ 0#64) ∧ (fs.isPipe fd = true → r = count)) ∨
  (isErrno r = true ∧ syscallError r = true ∧ (fs.writable fd = false → r = 0xfffffffffffffff7#64))

def readReply (fs : FileSystem) (fd : BitVec 32) (count : U64) (a : SyscallReply) : Prop :=
  (isErrno a.result = false ∧ fs.readable fd = true ∧ a.result ≤ count ∧ a.result ≤ 0x7ffff000#64 ∧
    a.result.toNat ≤ (fs.unread fd).length ∧
    (count = 0#64 ∨ fs.unread fd = [] ∨ a.result ≠ 0#64) ∧
    a.outputs = [((fs.unread fd).take a.result.toNat).map BitVec.ofFin]) ∨
  (isErrno a.result = true ∧ syscallError a.result = true ∧
    (fs.readable fd = false → a.result = 0xfffffffffffffff7#64) ∧ a.outputs = [[]])

def seekReply (fs : FileSystem) (fd : BitVec 32) (offset : U64) (whence : BitVec 32) (r : U64) : Prop :=
  (isErrno r = false ∧ fs.seek fd offset.toInt whence = some r.toNat) ∨
  (isErrno r = true ∧ syscallError r = true ∧
    ((fs.descriptors fd).isSome = false → r = 0xfffffffffffffff7#64))

def adviseReply (fs : FileSystem) (fd : BitVec 32) (len : U64) (advice : BitVec 32) (r : U64) : Prop :=
  (r = 0#64 ∧ fs.descriptors fd ≠ none ∧ 0 ≤ len.toInt ∧ advice ≤ 5#32) ∨
  (syscallError r = true ∧ (fs.descriptors fd = none → r = 0xfffffffffffffff7#64))

def accepts (fs : FileSystem) : Event interface → Prop
  | .reply _ (.syscall .write [.value fd, .input _, .value count] false) a =>
    fs.writeReady (fd.setWidth 32) count.toNat → a.signal = none ∧ writeReply fs (fd.setWidth 32) count a.result
  | .reply _ (.syscall .read [.value fd, .output _, .value count] false) a =>
    fs.readReady (fd.setWidth 32) count.toNat → a.signal = none ∧ readReply fs (fd.setWidth 32) count a
  | .reply _ (.syscall .lseek [.value fd, .value offset, .value whence] false) a =>
    a.signal = none ∧ seekReply fs (fd.setWidth 32) offset (whence.setWidth 32) a.result
  | .reply _ (.syscall .fadvise64 [.value fd, .value _, .value len, .value advice] false) a =>
    a.signal = none ∧ adviseReply fs (fd.setWidth 32) len (advice.setWidth 32) a.result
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
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,updateFiles] at *
      all_goals first | exact ih | subst_vars; rfl
    | act no => contradiction
    | reply answer =>
      obtain ⟨rfl,_⟩ := answer
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

def _root_.Rivet.cpuFeatures : List X86.Feature := .bmi1 :: requiredFeatures

structure Context where
  config : UserConfig
  footprint : Footprint
  initial : FileSystem
  features : config.Supports cpuFeatures

def spec (exit : Exit) : TraceSpec interface := ⟨fun _ => True, exit, False⟩

variable (X : Context)

def Transition (R Q : Continue) (E : Exit) : Prop :=
  ∀ σ (p : Program σ) x (endAt : Exit), (∀ b w, Q b w → p.After x b w) →
    (∀ t e, E t e → endAt t e) → X.footprint.Valid → (∀ b w, R b w → p.At x b w) →
    ∀ a v, R a v →
    p.Steps (fun _ _ _ => true) X.config X.footprint (outputWorld X.initial) (spec endAt) 0 x a v

inductive Run (post : Continue) (exit : Exit) : Visible → V → Prop
  | done {a v} (h : post a v) : Run post exit a v
  | retry {a v} (R Q : Continue) (start : R a v) (now : Transition X R Q exit)
      (next : ∀ b w, Q b w → Run post exit b w) : Run post exit a v

variable {X} {a : Visible} {v : V} {P Q : Continue} {E F : Exit}

theorem Run.step (R : Continue) (now : ∀ σ (p : Program σ) x (endAt : Exit),
    (∀ b w, R b w → p.After x b w) → (∀ t e, E t e → endAt t e) →
    p.Steps (fun _ _ _ => true) X.config X.footprint (outputWorld X.initial) (spec endAt) 0 x a v)
    (next : ∀ b w, R b w → Run X P E b w) : Run X P E a v := by
  refine .retry (fun b w => b = a ∧ w = v) R ⟨rfl,rfl⟩ ?_ next
  rintro σ p x e k f _ _ _ _ ⟨rfl,rfl⟩
  exact now σ p x e k f

theorem Run.bind (run : Run X P E a v) (live : ∀ b w, P b w → Run X Q F b w)
    (stopped : ∀ t e, E t e → F t e) : Run X Q F a v := by
  induction run with
  | done h => exact live _ _ h
  | retry R S start now _ ih =>
    exact .retry R S start (fun _ _ _ _ k endAt => now _ _ _ _ k fun t e h => endAt t e (stopped t e h)) ih

inductive Tree (X : Context) (exit : Exit) : Visible → V → Type
  | step {a : Visible} {v : V} (R Q : Continue) (start : R a v) (now : Transition X R Q exit)
      (next : ∀ b w, Q b w → Tree X exit b w) : Tree X exit a v

def Tree.holds : Tree X E a v → Continue
  | .step R .. => R

theorem Tree.entry (t : Tree X E a v) : t.holds a v := by
  cases t with | step _ _ start => exact start

def trees (X : Context) (E : Exit) : Program (Σ a v, Tree X E a v) where
  scope := .alone
  At x := x.2.2.holds
  Next | ⟨_, _, .step _ _ _ _ next⟩, y => ∃ b w q, y = ⟨b, w, next b w q⟩

theorem Tree.ends (p : Tree X E a v) : ((trees X E).plan 0).Ends ⟨a, v, p⟩ := by
  induction p with
  | step _ _ _ _ _ ih => exact .step fun _ ⟨_, _, _, e⟩ => e ▸ ih ..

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
    | retry R S start now _ ih => exact ⟨.step R S start now fun _ _ h => Classical.choice (ih _ _ h)⟩
  obtain ⟨p⟩ := built
  refine (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ (trees X E).scope.linux
    (outputWorld X.initial) (spec E) ((trees X E).plan 0) _ 0 ⟨_, _, p⟩ u v
    (Program.follows valid (.of_still (fun _ _ _ _ => id) fun _ _ => rfl) ?_) alone ready
    ⟨plain, idle, p.entry⟩ trivial ⟨0, _, rfl, .start⟩).2.2 id p.ends
  rintro ⟨u, w, R, S, start, now, next⟩ a v h
  exact now _ (trees X E) ⟨u, w, .step R S start now next⟩ E (fun b w q => ⟨⟨b, w, next b w q⟩, ⟨_, _, _, rfl⟩, (next b w q).entry⟩)
    (fun _ _ => id) valid (fun _ _ h => h) a v h

end Rivet.Internal
