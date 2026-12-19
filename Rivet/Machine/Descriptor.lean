module
public import Rivet.Machine.Calls

@[expose] public section
namespace X86.User.Linux
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {S : Scope} {fd start : U64}

abbrev adviseRow : Signature := .locking .fadvise64 .zero [Signature.fd .file,.long,.long,.int]

def adviseWords (u : UserRegs) :=
  [Param.int.truncate (u.gpr.get .rdi),u.gpr.get .rsi,u.gpr.get .rdx,Param.int.truncate (u.gpr.get .r10)]

theorem adviseDenied {x : State} {len advice : U64} (f : x.Inherits i fd.toNat)
    (args : List Marshalled) :
    ioFilter (ioPromises adviseRow i x fd [start,len,advice] args) ⟨0xfffffffffffffff7#64,[],none⟩ x = some x := by
  simp [ioFilter,admitIf,ioPromises,Signature.fdPromises,Signature.transferPromises,
    Signature.fd,Param.fdRefusal,State.notFound,FdNeed.refusal,FdInfo.lacks,Param.goodFd,State.goodFd,
    Signature.success,FdUse.closesOne,f.1,f.2.1,Signature.locking]
  by_cases missing : (x.since i x.fds).fdState fd.toNat = .free
  · simp [missing,show negErrno EBADF = 0xfffffffffffffff7#64 by decide]
  · simp [missing]

abbrev adviseRequest (u : UserRegs) := descriptorRequest adviseRow ((adviseWords u).map lentWord)

theorem advise_wp (passes : (v.kernel.task i).seccomp.Passes .fadvise64)
    (file : v.kernel.Inherits i (Param.int.truncate (u.gpr.get .rdi)).toNat)
    (num : u.gpr.get .rax = 221#64) (plain : v.kernel.Plain i)
    (asked : goal.allowed (v.asked i (adviseRequest u)).trace)
    (due : ∀ w, W.Reachable (v.asked i (adviseRequest u)).trace w →
      W.describes w i (adviseRequest u) ∧ (goal.mayWait ∨ W.willReply w i (adviseRequest u)))
    (offered : ∀ w, W.Reachable (v.asked i (adviseRequest u)).trace w →
      ∃ w2, W.Replies w i (adviseRequest u) ⟨0xfffffffffffffff7#64,[],none⟩ w2)
    (answered : ∀ a w w2, W.Reachable (v.asked i (adviseRequest u)).trace w →
      W.Replies w i (adviseRequest u) a w2 →
      let after := v.answered i (adviseRequest u) a
      goal.allowed after.trace ∧ a.signal = none ∧ Resumed Q (returned u a.result) after) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp num passes rfl ?_
  rw [dispatch,callNumber,num]
  refine toWord_wp (m := adviseRow.perform i (syscallArgs u)) ?_
  refine get_wp rfl ?_
  rw [KernelProgWp,KernelWp]
  simp only [KernelProg.bind,KernelProg.bind_assoc]
  have table {args ask} : adviseRow.onTable i v.kernel (adviseRow.words (syscallArgs u)) args ask =
      keepingPromises v.kernel (ioPromises adviseRow i v.kernel (Param.int.truncate (u.gpr.get .rdi))
        [u.gpr.get .rsi,u.gpr.get .rdx,Param.int.truncate (u.gpr.get .r10)] args) ask := by
    simp only [adviseRow,Signature.locking,Signature.onTable,FdUse.around,argNat,Signature.onFiles,FdUse.placing,
      fileUses,FileUse.reads,FileUse.writes,FileUse.moving,FileUse.onBody,FileUse.atStart,Answered.number,Answered.word]
    simp [Signature.words,syscallArgs,file.2]
    rfl
  rw [table]
  refine descriptor_wp (pins := []) (S := S) (row := adviseRow) (args := (adviseWords u).map lentWord) plain rfl rfl rfl ?_
    (adviseDenied (start := u.gpr.get .rsi) (len := u.gpr.get .rdx)
      (advice := Param.int.truncate (u.gpr.get .r10)) file ((adviseWords u).map lentWord)) asked due offered ?_
  · rfl
  intro a w w2 path reply
  obtain ⟨allowed,quiet,post⟩ := answered a w w2 path reply
  refine ⟨allowed,?_⟩
  rw [quiet]
  exact finish_wp (v := v.answered i (adviseRequest u) a) plain rfl post

abbrev seekRow : Signature := ⟨.lseek,.wide,[Signature.fd .seekable,.long,.checked (Check.range 0 SEEK_MAX) .int],.always,[],.uses⟩

def seekWords (u : UserRegs) :=
  [Param.int.truncate (u.gpr.get .rdi),u.gpr.get .rsi,Param.int.truncate (u.gpr.get .rdx)]

theorem seekDenied {x : State} {whence : U64} (f : x.Inherits i fd.toNat)
    (args : List Marshalled) :
    ioFilter (ioPromises seekRow i x fd [start,whence] args) ⟨0xfffffffffffffff7#64,[],none⟩ x = some x := by
  simp [ioFilter,admitIf,ioPromises,Signature.fdPromises,Signature.transferPromises,
    Signature.fd,Param.fdRefusal,State.notFound,FdNeed.refusal,FdInfo.lacks,Param.goodFd,State.goodFd,
    Signature.success,FdUse.closesOne,f.1,f.2.1]
  by_cases missing : (x.since i x.fds).fdState fd.toNat = .free
  · simp [missing,show negErrno EBADF = 0xfffffffffffffff7#64 by decide]
  · simp [missing]

abbrev seekRequest (u : UserRegs) := descriptorRequest seekRow ((seekWords u).map lentWord)

theorem seek_wp (passes : (v.kernel.task i).seccomp.Passes .lseek)
    (file : v.kernel.Inherits i (Param.int.truncate (u.gpr.get .rdi)).toNat)
    (num : u.gpr.get .rax = 8#64) (plain : v.kernel.Plain i)
    (asked : goal.allowed (v.asked i (seekRequest u)).trace)
    (due : ∀ w, W.Reachable (v.asked i (seekRequest u)).trace w →
      W.describes w i (seekRequest u) ∧ (goal.mayWait ∨ W.willReply w i (seekRequest u)))
    (offered : ∀ w, W.Reachable (v.asked i (seekRequest u)).trace w →
      ∃ w2, W.Replies w i (seekRequest u) ⟨0xfffffffffffffff7#64,[],none⟩ w2)
    (answered : ∀ a w w2, W.Reachable (v.asked i (seekRequest u)).trace w →
      W.Replies w i (seekRequest u) a w2 →
      let after := v.answered i (seekRequest u) a
      goal.allowed after.trace ∧ a.signal = none ∧ Resumed Q (returned u a.result) after) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp num passes rfl ?_
  rw [dispatch,callNumber,num]
  refine toWord_wp (m := seekRow.perform i (syscallArgs u)) ?_
  refine get_wp rfl ?_
  rw [KernelProgWp,KernelWp]
  simp only [KernelProg.bind,KernelProg.bind_assoc]
  have table {args ask} : seekRow.onTable i v.kernel (seekRow.words (syscallArgs u)) args ask =
      keepingPromises v.kernel (ioPromises seekRow i v.kernel (Param.int.truncate (u.gpr.get .rdi))
        [u.gpr.get .rsi,Param.int.truncate (u.gpr.get .rdx)] args) ask := by
    simp only [seekRow,Signature.onTable,FdUse.around,argNat,Signature.onFiles,FdUse.placing,
      fileUses,FileUse.seeks,FileUse.moving,FileUse.onBody,FileUse.atStart,Answered.number,Answered.word]
    have absent : v.kernel.openFiles.names.get (Bits.toNat (Param.truncate (u.gpr.get .rdi) (Signature.fd .seekable))) = none := file.2.2.1
    simp [Signature.words,syscallArgs,absent,plain.single]
    rfl
  rw [table]
  refine descriptor_wp (pins := []) (S := S) (row := seekRow) (args := (seekWords u).map lentWord) plain rfl rfl rfl ?_
    (seekDenied (start := u.gpr.get .rsi)
      (whence := Param.int.truncate (u.gpr.get .rdx)) file ((seekWords u).map lentWord)) asked due offered ?_
  · simp only [wellFormedReply,Signature.admits,Result.allows,seekRow,show isErrno 0xfffffffffffffff7#64 = true from rfl,Bool.true_or,Bool.and_true]
    split <;> simp [show isErrno 0xfffffffffffffff7#64 = true from rfl,seekWords,lentWord]
  intro a w w2 path reply
  obtain ⟨allowed,quiet,post⟩ := answered a w w2 path reply
  refine ⟨allowed,?_⟩
  rw [quiet]
  exact finish_wp (v := v.answered i (seekRequest u) a) plain rfl post

end X86.User.Linux
