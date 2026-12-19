-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Rivet to track FS and vector state and make descriptor constraints local.
module

public import Rivet.Machine.Program
public import X86Proof.Proofs.Current
public import X86Proof.Proofs.Holds

/-! Rules for stays in Linux: going back to the program, `exit_group` and `write`. -/

@[expose] public section
namespace X86.User
open Linux
variable {κ ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}

theorem World.Passive.of_still (still : ∀ w task a w', ¬ W.Moves w task a w')
    (free : ∀ w task, W.willMove w task = false) : W.Passive :=
  ⟨fun _ _ _ _ => still _ _ _ _, fun _ _ owes => nomatch owes.symm.trans (free _ _)⟩

theorem KernelProg.bind_assoc {α β γ : Type} (g : α → KernelProg interface κ β)
    (k : β → KernelProg interface κ γ) : (m : KernelProg interface κ α) →
    (m.bind g).bind k = m.bind fun a => (g a).bind k
  | .ret _ | .exit _ => rfl
  | .ask q rest => congrArg (KernelProg.ask q) (funext fun a => bind_assoc g k (rest a))

theorem KernelWp.mono {K : Kernel interface κ} {pins v} :
    {q : KernelReq interface κ} → {P Q : q.Ans → View interface κ → Prop} →
      KernelWp f K W goal i pins v q P →
    (∀ a y, P a y → Q a y) → KernelWp f K W goal i pins v q Q
  | .peek _, _, _, w, _ | .rmw .., _, _, w, _ | .spawn .., _, _, w, _ | .exec .., _, _, w, _ => w
  | .unpin _, _, _, w, k | .drain, _, _, w, k | .drainOther _, _, _, w, k
  | .flushCode _, _, _, w, k => k _ _ w
  | .getModify _, _, _, w, k | .pin _, _, _, w, k | .block _, _, _, w, k | .fork _, _, _, w, k
  | .notify _, _, _, w, k | .send .., _, _, w, k => ⟨w.1, k _ _ w.2⟩
  | .choose _, _, _, w, k => fun a allowed => k _ _ (w a allowed)
  | .scanNonzero .., _, _, w, k => fun used => ⟨(w used).1, k _ _ (w used).2⟩
  | .pinRead _, _, _, w, k | .pinLoose _, _, _, w, k =>
    ⟨w.1, fun seen same => k _ _ (w.2 seen same)⟩
  | .load .., _, _, w, k => ⟨w.1, fun seen same => ⟨(w.2 seen same).1, k _ _ (w.2 seen same).2⟩⟩
  | .store .., _, _, w, k => ⟨w.1, w.2.1, k _ _ w.2.2⟩
  | .receive .., _, _, w, k => ⟨w.1, fun x reached => ⟨(w.2 x reached).1, (w.2 x reached).2.1,
    fun a y z fits replies => ((w.2 x reached).2.2 a y z fits replies).imp_right (k _ _)⟩⟩

/-! ## A request and its reply -/

def View.asked (v : View interface κ) (i : Nat) (q : Request) : View interface κ :=
  v.note (.request i q)

def View.answered (v : View interface κ) (i : Nat) (q : Request) (a : q.Reply) : View interface κ :=
  (v.asked i q).note (.reply i q a)

theorem admitIf_some {α : Type} {fits : α → Bool} {a} {x y : κ} :
    admitIf fits a x = some y ↔ fits a = true ∧ x = y := by
  simp [admitIf]

namespace Linux
variable {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope}

/-! ## Going back -/

/-- `Q` holds whatever became of the state that `clobberOnReturn` may change. -/
def Resumed (Q : UserRegs → View interface State → Prop) (u : UserRegs)
    (v : View interface State) : Prop :=
  ∀ junk, Q (clobber u junk) v

theorem get_wp {k : State → M UserRegs} (granted : v.Intact S.linux pins)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins v) :
    KernelProgWp f S.linux W goal i Q (get.bind k) pins v :=
  ⟨⟨granted, id⟩, rest⟩

theorem change_wp {g : State → State} {k : State → M UserRegs} {x : State} (new : g v.kernel = x)
    (keeps : v.Keeps S.linux i { v with kernel := x } pins)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins { v with kernel := x }) :
    KernelProgWp f S.linux W goal i Q ((getModifyState g).bind k) pins v :=
  ⟨new ▸ keeps, new ▸ rest⟩

theorem resume_wp (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (post : Resumed Q u v) : KernelProgWp f S.linux W goal i Q (exitToUser i u) pins v := by
  refine get_wp granted ?_
  simp only [KernelProg.bind, pure, plain.alive, returnLive, refreshRseq,
    plain.noSequences]
  exact fun _ _ => post ..

theorem inSet_not {set : U64} {number} (held : sigismember set number = true) :
    sigismember (~~~set) number = false := by
  simp_all [sigismember, Bits.bit]

theorem State.Plain.quiet {x : State} (plain : x.Plain i) : x.pending.filter
    (fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo) = [] :=
  List.filter_eq_nil_iff.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]

theorem State.Plain.calm {x : State} (plain : x.Plain i) : x.signalPending i = false := by
  simp only [signalPending, ThreadGroup.dying, plain.alive, plain.going, plain.uncut]
  exact List.any_eq_false.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]

theorem State.Plain.stores {x : State} (plain : x.Plain i) :
    x.writesFiles = false ∧ x.alone = true := by
  exact ⟨by simp [MmState.writesFiles,plain.privateExit.files],plain.privateExit.alone⟩

theorem State.Plain.singleThreaded {x : State} (plain : x.Plain i) : x.singleThreaded = true := by
  simp [State.singleThreaded, plain.single, (Bool.and_eq_true_iff.1 plain.stores.2).1]

theorem State.Plain.idle {x : State} (plain : x.Plain i) : x.mustDeliver i = false :=
  Bool.or_eq_false_iff.2 ⟨plain.going,
    List.any_eq_false.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]⟩

theorem finish_wp {result} (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (post : Resumed Q { u with gpr := u.gpr.set .rax result } v) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins v := by
  refine get_wp granted ?_
  simp only [exitOrDeliver, refreshRseq, plain.noSequences, plain.uncut, plain.idle, plain.unwoken,
    plain.calm]
  exact resume_wp plain granted post

theorem KernelWp.intact {q P} (granted : v.Intact S.linux pins)
    (w : KernelWp f S.linux W goal i pins v q P) : v.Grants S.linux q.ranges ∧
      KernelWp f S.linux W goal i pins v q fun a y =>
        P a y ∧ y.Intact S.linux (q.pinnedAfter (S.linux.space v.kernel) pins) := by
  cases q <;> simp_all +contextual [KernelWp, View.Keeps, View.Intact, View.Grants, View.note,
    KernelReq.ranges, KernelReq.pinnedAfter, Pin.intact, Buffer.pin]
  all_goals grind

/-- The stack does not grow for a call whose buffers are promised. -/
theorem paging_wp {c} (granted : v.Intact S.linux pins)
    (w : KernelProgWp f S.linux W goal i Q c pins v) :
    KernelProgWp f S.linux W goal i Q (growingStack [] c) pins v := by
  induction c generalizing pins v with
  | ret | exit => exact w
  | ask q k ih =>
    have ⟨grants, next⟩ := KernelWp.intact granted w
    have rest : KernelProgWp f S.linux W goal i Q (.ask q fun a => growingStack [] (k a)) pins v :=
      next.mono fun a y h => ih a h.2 h.1
    cases q
    case peek | rmw => exact w.elim
    case pinRead | pin | pinLoose | load | store =>
      have reached := MmState.reached (Bool.and_eq_true_iff.1 grants).1
      refine get_wp granted ?_
      simp only [KernelReq.ranges, List.filter, reached]
      exact rest
    all_goals exact rest

theorem interrupt_wp (plain : v.kernel.Plain i) (post : Resumed Q u v) :
    KernelProgWp f S.linux W goal i Q (enter .any S i u .interrupt) [] v :=
  resume_wp plain rfl post

theorem pageFault_wp {la : U64} {acc : Access} {cause : PageFaultCause} {a : PAddr}
    (plain : v.kernel.Plain i) (promised : v.kernel.space.lookup acc.kind la.toNat = some a)
    (post : Resumed Q u v) :
    KernelProgWp f S.linux W goal i Q (enter .any S i u (.fault (.pageFault la acc cause))) []
      v := by
  refine get_wp rfl ?_
  rw [promised]
  exact resume_wp plain rfl post

/-! ## System calls -/

def returned (u : UserRegs) (result : U64) : UserRegs := { u with gpr := u.gpr.set .rax result }

theorem systemCall_wp {number : U64} (rax : u.gpr.get .rax = number)
    (passes : ∀ args, (v.kernel.task i).seccomp (number.field 0 32) args = none)
    (other : (number.field 0 32 == Sysno.restart_syscall.number) = false)
    (wp : KernelProgWp f S.linux W goal i Q (dispatch .any S i u) [] v) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine get_wp rfl ?_
  simp only [callNumber, rax, other, passes]
  exact wp

theorem toWord_ofWord {result} : toWord (ofWord result) = .ret result := by
  rw [ofWord]
  split
  · exact congrArg KernelProg.ret (by simp [negErrno, errnoOf, -BitVec.toNat_neg])
  · rfl

/-- A word that is turned into a failure and back is returned as it was. -/
theorem toWord_wp {k : U64 → M UserRegs} : {m : M U64} → ∀ {pins v},
    KernelProgWp f S.linux W goal i Q (m.bind k) pins v →
    KernelProgWp f S.linux W goal i Q ((toWord (m.bind ofWord)).bind k) pins v
  | .ret _, _, _, w => by rw [KernelProg.bind, toWord_ofWord]; exact w
  | .exit (.fail _), _, _, w => w.elim
  | .exit (.thread _), _, _, w | .exit .unmodelled, _, _, w => w
  | .ask _ _, _, _, w => KernelWp.mono w fun _ _ => toWord_wp

theorem dispatch_exitGroup (number : u.gpr.get .rax = 231#64) :
    dispatch .any S i u =
      (toWord (exitGroup i (.exited ((u.gpr.get .rdi).slice 0 8)))).bind (syscallReturn i u) := by
  rw [dispatch, callNumber, number]
  rfl

variable {status : ExitStatus}

theorem State.PrivateExit.leaves {x : State} (h : x.PrivateExit i) (own : x.tasks = [x.task i])
    (live : x.groupExit = none) :
    leavesWord (setGroupExit status x) (x.task i) = .ret true := by
  have quiet : x.sharers.isEmpty := (Bool.and_eq_true_iff.mp h.alone).1
  have unseen (a : PAddr) : x.fileOffsetAt a = none := by simp [Frames.fileOffsetAt,h.cache]
  have noFile (key : FutexKey) : (setGroupExit status x).futexFile key = none := by
    unfold State.futexFile
    split
    · rfl
    change (x.space.lookup .read _).bind x.fileOffsetAt = none
    cases x.space.lookup .read key.address.toNat
    · rfl
    exact unseen _
  have noShare (a : Nat) : x.sharedAt a 4 = false := by
    simp [MmState.sharedAt,h.shared,Table.get_const]
  have no (a : Nat) : (setGroupExit status x).sharedAt a 4 = false := noShare a
  simp only [leavesWord,no, Bool.and_false, Bool.false_eq_true,↓reduceIte,
    State.isInternalFutex,noFile,Option.isNone_none,Bool.and_true]
  simp [setGroupExit,ThreadGroup.dying,live,h.prompt,h.child,quiet,own,h.files]
  rfl

theorem exitObserved (plain : v.kernel.Plain i) (h : v.kernel.PrivateExit i)
    (post : goal.post v.trace status) :
    KernelProgWp f S.linux W goal i Q
      ((toWord (do
        let x ← getModifyState fun y => if y.dying then y else setGroupExit status y
        if x.dying then exitThread i status
        else do releaseThreadMemory (x.task i) true; syncAndExit i status)).bind (syscallReturn i u)) [] v := by
  refine change_wp (x := setGroupExit status v.kernel)
    (by simp [ThreadGroup.dying,plain.alive]) ⟨rfl,fun _ => switchTo_alone h.alone⟩ ?_
  simp only [KernelProg.bind,ThreadGroup.dying,plain.alive,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    releaseThreadMemory,exitRobustList,h.robust,bne_self_eq_false]
  cases clear : (v.kernel.task i).clearChildTid != 0#64
  case' true =>
    refine get_wp rfl ?_
    simp only [KernelProg.bind,h.leaves plain.own plain.alive]
  all_goals refine get_wp rfl ?_
  all_goals
    have noSync : (setGroupExit status v.kernel).writesFiles = false := plain.stores.1
    simp only [KernelProg.bind,noSync]
    show KernelProgWp _ _ _ _ _ _ (.exit (.thread (processEnd i status))) _ _
    rw [KernelProgWp,processEnd]
    simp [setGroupExit,plain.root,State.alone,plain.alive,show v.kernel.sharers.isEmpty = true from
      (Bool.and_eq_true_iff.mp h.alone).1,show v.kernel.otherSpaces.isEmpty = true from
      (Bool.and_eq_true_iff.mp h.alone).2]
    cases hs : status.nextProgram <;> simp [Option.filter,hs] <;> exact ⟨id,post⟩

theorem exitGroup_wp (plain : v.kernel.Plain i)
    (passes : (v.kernel.task i).seccomp.Passes .exit_group) (number : u.gpr.get .rax = 231#64)
    (allow : ∀ t, goal.allowed t)
    (post : ∀ n, goal.post (withNotice i v.trace n) (.exited ((u.gpr.get .rdi).slice 0 8))) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  have h := plain.privateExit
  refine systemCall_wp number passes rfl ?_
  rw [dispatch_exitGroup number]
  refine change_wp rfl ⟨rfl, id⟩ ?_
  simp only [KernelProg.bind,ThreadGroup.dying,plain.alive,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  cases e : v.kernel.exitObservable
  · show KernelProgWp _ _ _ _ _ _ (.exit (.thread _)) _ _
    rw [KernelProgWp,processEnd,ite_eq_left (by exact Bool.and_eq_true_iff.2 ⟨plain.root,h.alone⟩)]
    exact ⟨id,post none⟩
  · intro b _
    cases b
    · exact exitObserved plain h (post none)
    · refine ⟨allow _,?_⟩
      exact exitObserved plain h (post (some (.ending (some (.exited ((u.gpr.get .rdi).slice 0 8))))))

/-- The registers of `read` and `write`. -/
structure Transfer (g : Table Gpr U64) (number fd start count : U64) : Prop where
  rax : g.get .rax = number
  rdi : Param.int.truncate (g.get .rdi) = fd
  rsi : g.get .rsi = start
  rdx : g.get .rdx = count
  low : start.toNat ≤ taskSize

variable {fd start count : U64} {bytes : List Byte}

theorem Transfer.entered {g number} (t : Transfer g number fd start count) (rcx r11 : U64) :
    Transfer ((g.set .rcx rcx).set .r11 r11) number fd start count :=
  ⟨t.rax, t.rdi, t.rsi, t.rdx, t.low⟩

def lentWord (w : U64) : Marshalled := ⟨.value w, none, none⟩

theorem grants_one {kind : AccessKind}
    (h : PointsTo v.kernel.space f v.mem kind start.toNat bytes) :
    v.Grants S.linux [⟨start, bytes.length, kind⟩] :=
  (Bool.and_true _).trans h.granted

theorem borrow_wp {k : List Byte → M UserRegs}
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (rest : KernelProgWp f S.linux W goal i Q (k bytes)
      ({ Buffer.pin ⟨start, bytes.length, .read⟩ v.kernel.space with loose := true } :: pins) v) :
    KernelProgWp f S.linux W goal i Q (.ask (.pinLoose ⟨start, bytes.length, .read⟩) k) pins v := by
  refine ⟨grants_one buffer, fun seen same => ?_⟩
  rw [View.loc, Buffer.loc_eq]
  exact (buffer.seen same).symm ▸ rest

theorem refuses_held {kind} (h : PointsTo v.kernel.space f v.mem kind start.toNat bytes) :
    v.kernel.bufferMustFault ⟨start, bytes.length, kind⟩ = false := by
  cases bytes with
  | nil => rfl
  | cons =>
    have ⟨_, found, _⟩ := h.head
    simp [MmState.bufferMustFault, MmState.mustFault,
      show v.kernel.pages.space.lookup _ _ = _ from found]

/-- A call with one buffer, which does not fault. -/
theorem perform_wp {call needs use locks raises fds} {k : U64 → M UserRegs} {a b c : U64} {more}
    (good : v.kernel.bufferMustFault
      (use.buffer [Param.int.truncate a, use.truncate b, c] (use.truncate b)) = false)
    (rest : KernelProgWp f S.linux W goal i Q
      ((Signature.invoke
      ⟨call, .wide, [Signature.fd needs, use, .long], locks, raises, fds⟩ i v.kernel
      [Param.int.truncate a, use.truncate b, c] (fun _ => true)
      (marshalArg [Param.int.truncate a, use.truncate b, c])).bind k) [] v) :
    KernelProgWp f S.linux W goal i Q
      ((Signature.perform
      ⟨call, .wide, [Signature.fd needs, use, .long], locks, raises, fds⟩ i
      (a :: b :: c :: more)).bind k) [] v := by
  refine get_wp rfl ?_
  show KernelProgWp _ _ _ _ _ _
    (KernelProg.bind (if (false || (_ && MmState.bufferMustFault _ _ || false)) = true
    then _ else _) _) _ _
  erw [good, Bool.and_false]
  exact rest

/-! ## `write` -/

def sentBytes (bytes : List Byte) (most : Nat) : Marshalled := ⟨.input bytes, none, some most⟩

def anyResult (_ : U64) : Bool := true

theorem lend_bytes {size : Nat} (low : start.toNat ≤ taskSize) :
    marshalIn pinData [⟨start, size, .read⟩] (some size) =
      .ask (.pinLoose ⟨start, size, .read⟩) fun bytes => .ret (sentBytes (bytes ++ []) size) := by
  simp only [marshalIn, mapM, pinData, demandUserStart, (leb_iff ..).2 low]
  rfl

abbrev writeRow : Signature :=
  ⟨.write, .wide, [Signature.fd .writable, .inCounted 2, .long], .always,
    [.sigpipe, .sigxfsz], .writes⟩

def ioPromises (row : Signature) (i : Nat) (x : State) (fd : U64) (rest : List U64) (args : List Marshalled) (y : State) :=
  let words := fd :: rest
  let excused := fun result => row.admits words args (fun _ => false) result ||
    (result == negErrno EFAULT && args.any (·.arg == .fault))
  (row.fdPromises (y.since i x.fds) words (args.map (·.arg.contents)) excused).map
    (fun fits (a : SyscallReply) => fits a.result) ++
    row.transferPromises (y.since i x.fds) fd.toNat (x.fillsApart args 1)

def ioFilter (promises : State → List (SyscallReply → Bool)) (a : SyscallReply) (y : State) :=
  admitIf (·.all fun fits => fits a) (promises y) y

theorem writeDenied {x : State} (f : x.Inherits i fd.toNat) (args : List Marshalled) :
    ioFilter (ioPromises writeRow i x fd [start,count] args) ⟨0xfffffffffffffff7#64,[],none⟩ x = some x := by
  simp [ioFilter,admitIf,ioPromises,Signature.fdPromises,Signature.transferPromises,
    Signature.fd,Param.fdRefusal,State.notFound,FdNeed.refusal,FdInfo.lacks,Param.goodFd,State.goodFd,
    Signature.success,FdUse.closesOne,f.1,f.2.1]
  by_cases missing : (x.since i x.fds).fdState fd.toNat = .free
  · simp [missing,show negErrno EBADF = 0xfffffffffffffff7#64 by decide]
  · simp [missing]

theorem on_write {x : State} (f : x.Inherits i fd.toNat) {args ask} :
    writeRow.onTable i x [fd,start,count] args ask =
      keepingPromises x (ioPromises writeRow i x fd [start,count] args) ask := by
  simp only [Signature.onTable, FdUse.around, argNat, Signature.onFiles,
    FdUse.placing, fileUses, FileUse.reads, FileUse.writes, FileUse.moving, FileUse.onBody,
    FileUse.atStart, Answered.number, Answered.word]
  simp [f.2]
  rfl

theorem send_write {x : State} (low : start.toNat ≤ taskSize)
    (f : x.Inherits i fd.toNat) :
    (writeRow.invoke i x [fd, start, count] (fun _ => true)
      (marshalArg [fd, start, count])).bind (syscallReturn i u) =
          .ask (.pinLoose ⟨start, count.toNat, .read⟩) fun bytes =>
      ((keepingPromises x (ioPromises writeRow i x fd [start,count]
          [lentWord fd, sentBytes (bytes ++ []) count.toNat, lentWord count])
        (drainThenSend i writeRow anyResult
          [lentWord fd, sentBytes (bytes ++ []) count.toNat, lentWord count])).bind
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (writeRow.mayRaise [])).toList).bind
          fun _ =>
          .ret a.result).bind (syscallReturn i u) := by
  simp only [Signature.invoke, on_write f]
  show ((((marshalIn pinData [⟨start, _, _⟩] _).bind _).bind _).bind _).bind _ = _
  exact lend_bytes low ▸ rfl

def writeRequest (fd count : U64) (bytes : List Byte) : Request :=
  .syscall .write [.value fd,.input bytes,.value count] false

abbrev descriptorRequest (row : Signature) (args : List Marshalled) : Request :=
  .syscall row.call (args.map (·.arg)) false

theorem descriptor_wp {row : Signature} {args : List Marshalled} {fits : U64 → Bool}
    {promises : State → List (SyscallReply → Bool)} {next : SyscallReply → M UserRegs}
    (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (slow : row.result.interruptible = true) (noOut : args.filterMap (·.out) = [])
    (ebad : wellFormedReply fits args ⟨0xfffffffffffffff7#64,[],none⟩ = true)
    (success : ioFilter promises ⟨0xfffffffffffffff7#64,[],none⟩ v.kernel = some v.kernel)
    (asked : goal.allowed (v.asked i (descriptorRequest row args)).trace)
    (due : ∀ w, W.Reachable (v.asked i (descriptorRequest row args)).trace w →
      W.describes w i (descriptorRequest row args) ∧ (goal.mayWait ∨ W.willReply w i (descriptorRequest row args)))
    (offered : ∀ w, W.Reachable (v.asked i (descriptorRequest row args)).trace w →
      ∃ w2, W.Replies w i (descriptorRequest row args) ⟨0xfffffffffffffff7#64,[],none⟩ w2)
    (answered : ∀ a w w2, W.Reachable (v.asked i (descriptorRequest row args)).trace w →
      W.Replies w i (descriptorRequest row args) a w2 →
      let after := v.answered i (descriptorRequest row args) a
      goal.allowed after.trace ∧ KernelProgWp f S.linux W goal i Q (next a) pins after) :
    KernelProgWp f S.linux W goal i Q
      ((keepingPromises v.kernel promises (drainThenSend i row fits args)).bind next) pins v := by
  unfold keepingPromises
  split
  all_goals
    refine get_wp granted ?_
    simp only [KernelProg.bind,plain.singleThreaded,plain.stores.1,sendAndReceive,slow,Bool.not_false,Bool.and_true,↓reduceIte]
    have still : expose i v.kernel = v.kernel := ite_eq_left (beq_iff_eq.2 plain.single)
    refine ⟨?_,?_⟩
    · rw [still]; exact ⟨granted,id⟩
    simp only [KernelProg.bind,plain.uncut,still,Bool.false_eq_true,↓reduceIte]
    refine ⟨⟨asked,granted,id⟩,plain.calm, fun w path => ⟨due w path,?_,?_⟩⟩
  case isTrue.refine_2.refine_1 =>
    intro _
    obtain ⟨w2,reply⟩ := offered w path
    exact ⟨_,v.kernel,w2,admitIf_some.mpr ⟨ebad,rfl⟩,reply⟩
  case isFalse.refine_2.refine_1 =>
    intro _
    obtain ⟨w2,reply⟩ := offered w path
    refine ⟨_,v.kernel,w2,?_,reply⟩
    unfold ioFilter at success
    simp only [admitIf_some.mpr ⟨ebad,rfl⟩,Option.bind_some,orRefusal,success]
    rfl
  all_goals intro a state w2 accepted reply
  case' isFalse.refine_2.refine_2 =>
    obtain ⟨z,earlier,other⟩ := Option.bind_eq_some_iff.mp accepted
    have eq : z = state := by
      simp only [orRefusal,admitIf] at other
      split at other
      · exact Option.some.inj other
      · split at other
        · exact Option.some.inj other
        · contradiction
    subst state
    clear accepted
    have accepted := earlier
  all_goals
    obtain ⟨ok,rfl⟩ := admitIf_some.mp accepted
    obtain ⟨allowed,post⟩ := answered a w w2 path reply
    refine ⟨⟨allowed,granted,id⟩,?_⟩
    simp only [unmarshal,noOut,List.zip_nil_left]
    exact post

theorem write_wp (passes : (v.kernel.task i).seccomp.Passes .write)
    (file : v.kernel.Inherits i fd.toNat) (t : Transfer u.gpr 1#64 fd start count) (plain : v.kernel.Plain i)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (size : count.toNat = bytes.length)
    (asked : goal.allowed (v.asked i (writeRequest fd count bytes)).trace)
    (due : ∀ w, W.Reachable (v.asked i (writeRequest fd count bytes)).trace w →
      W.describes w i (writeRequest fd count bytes) ∧ (goal.mayWait ∨ W.willReply w i (writeRequest fd count bytes)))
    (offered : ∀ w, W.Reachable (v.asked i (writeRequest fd count bytes)).trace w →
      ∃ w2, W.Replies w i (writeRequest fd count bytes) ⟨0xfffffffffffffff7#64,[],none⟩ w2)
    (answered : ∀ a w w2, W.Reachable (v.asked i (writeRequest fd count bytes)).trace w →
      W.Replies w i (writeRequest fd count bytes) a w2 →
      let after := v.answered i (writeRequest fd count bytes) a
      goal.allowed after.trace ∧ a.signal = none ∧ Resumed Q (returned u a.result) after) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp t.rax passes rfl ?_
  obtain ⟨number, rfl, rfl, rfl, low⟩ := t
  rw [dispatch, callNumber, number]
  refine toWord_wp (perform_wp (use := .inCounted 2) (size ▸ refuses_held buffer :) ?_)
  erw [send_write low file, size]
  have granted := (grants_one (S := S) buffer).pin (pins := []) rfl
  refine borrow_wp buffer ?_
  rw [List.append_nil, KernelProg.bind_assoc]
  let descriptor := Param.int.truncate (u.gpr.get .rdi)
  let args := [lentWord descriptor, sentBytes bytes bytes.length, lentWord (u.gpr.get .rdx)]
  have ebad : wellFormedReply anyResult args ⟨0xfffffffffffffff7#64,[],none⟩ = true :=
    by rfl
  refine descriptor_wp plain granted rfl rfl ebad
    (writeDenied (start := u.gpr.get .rsi) (count := u.gpr.get .rdx) file args)
    asked due offered ?_
  intro a w w2 path reply
  obtain ⟨allowed,quiet,post⟩ := answered a w w2 path reply
  refine ⟨allowed,?_⟩
  show KernelProgWp _ _ _ _ _ _ (((forM _ (Option.toList _)).bind _).bind _) _ _
  rw [quiet]
  exact finish_wp (v := v.answered i (writeRequest descriptor (u.gpr.get .rdx) bytes) a) plain granted post

end Linux
end X86.User
