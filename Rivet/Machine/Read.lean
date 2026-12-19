module
public import Rivet.Machine.Calls

@[expose] public section
namespace X86.User.Linux
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {S : Scope} {fd start count : U64} {bytes : List Byte}

abbrev readRow : Signature :=
  ⟨.read, .wide, [Signature.fd .readable, .outReceived 2, .long], .always, [], .reads⟩

def readArgs (fd start count : U64) : List Marshalled :=
  [lentWord fd, ⟨.output count.toNat,
    some (outAtLeast [⟨start,count.toNat,.write⟩] (min · count.toNat)), some count.toNat⟩, lentWord count]

def readPromises (i : Nat) (x : State) (fd start count : U64) (args : List Marshalled) (y : State) :=
  let words := [fd,start,count]
  let excused := fun result => readRow.admits words args (fun _ => false) result ||
    (result == negErrno EFAULT && args.any (·.arg == .fault))
  (readRow.fdPromises (y.since i x.fds) words (args.map (·.arg.contents)) excused).map
    (fun fits (a : SyscallReply) => fits a.result) ++
    readRow.transferPromises (y.since i x.fds) fd.toNat (x.fillsApart args 1)

def readFilter (promises : State → List (SyscallReply → Bool)) (a : SyscallReply) (y : State) :=
  admitIf (·.all fun fits => fits a) (promises y) y

theorem readDenied {x : State} (f : x.Inherits i fd.toNat) (rs : List Reading)
    (args : List Marshalled) :
    readFilter (readPromises i x fd start count args) ⟨0xfffffffffffffff7#64,[[]],none⟩
      {x with readings := rs} = some {x with readings := rs} := by
  have kind := show (({x with readings := rs}.since i x.fds).fdInfo fd.toNat).kind = none from f.1
  have access := show (({x with readings := rs}.since i x.fds).fdInfo fd.toNat).access = none from f.2.1
  simp [readFilter,admitIf,readPromises,Signature.fdPromises,Signature.transferPromises,
    Signature.fd,Param.fdRefusal,State.notFound,FdNeed.refusal,FdInfo.lacks,Param.goodFd,State.goodFd,
    Signature.success,FdUse.closesOne,kind,access]
  by_cases missing : (({x with readings := rs}.since i x.fds).fdState fd.toNat) = .free
  · simp [missing, show negErrno EBADF = 0xfffffffffffffff7#64 by decide]
  · simp [missing]

theorem on_read {x : State} (f : x.Inherits i fd.toNat) {args ask} :
    readRow.onTable i x [fd,start,count] args ask =
    readingSignals i fd.toNat x (x.recordRoom args)
      (keepingPromises x (readPromises i x fd start count args) ask) := by
  simp only [Signature.onTable, FdUse.around, argNat, Signature.onFiles,
    FdUse.placing, fileUses, FileUse.reads, FileUse.writes, FileUse.moving, FileUse.onBody,
    FileUse.atStart, Answered.number, Answered.word]
  simp [f.2]
  rfl

theorem send_read {x : State} (low : start.toNat ≤ taskSize) (active : ∀ page, x.mm.lazyFree page = false)
    (f : x.Inherits i fd.toNat) :
    (readRow.invoke i x [fd, start, count] (fun _ => true)
      (marshalArg [fd, start, count])).bind (syscallReturn i u) =
          .ask (.pinLoose ⟨start, count.toNat, .write⟩) fun _ =>
      (.ask (.unpin (·.kind == .write)) fun _ =>
      ((readingSignals i fd.toNat x (x.recordRoom (readArgs fd start count))
        (keepingPromises x (readPromises i x fd start count (readArgs fd start count))
          (drainThenSend i readRow anyResult (readArgs fd start count)))).bind
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (readRow.mayRaise [])).toList).bind
          fun _ =>
          .ret a.result).bind (syscallReturn i u)) := by
  simp only [Signature.invoke, on_read f]
  have pinned : pinData ⟨start,count.toNat,.write⟩ =
      .ask (.pinLoose ⟨start,count.toNat,.write⟩) (fun xs => .ret xs) := by
    simp only [pinData,demandUserStart,(leb_iff ..).2 low]
    rfl
  have pin : pinOutputs (readArgs fd start count) =
      .ask (.pinLoose ⟨start,count.toNat,.write⟩) (fun _ => .ret ()) := by
    change (forM (fun x => void (pinData x)) [⟨start,count.toNat,.write⟩]) = _
    rw [forM,pinned]
    rfl
  have marshalled : mapM (marshalArg [fd,start,count])
      ([Signature.fd .readable,Param.outReceived 2,Param.long].zip [fd,start,count]) =
        .ret (readArgs fd start count) := rfl
  have fill (m : M SyscallReply) : fillingFreed x.mm (outputs (readArgs fd start count))
      (readRow.filled (readArgs fd start count)) m = m := by
    have no (r : Buffer) : x.mm.freedUnder r = [] := List.filter_eq_nil_iff.mpr fun a _ => by simp [active]
    simp [fillingFreed,no]
  have ret {α β : Type} (a : α) (k : α → M β) : (KernelProg.ret a >>= k) = k a := rfl
  simp only [marshalled,ret,fill,pin]
  rfl

def readRequest (fd count : U64) : Request :=
  .syscall .read [.value fd,.output count.toNat,.value count] false

theorem read_wp (passes : (v.kernel.task i).seccomp.Passes .read)
    (file : v.kernel.Inherits i fd.toNat) (t : Transfer u.gpr 0#64 fd start count) (plain : v.kernel.Plain i)
    (active : ∀ page, v.kernel.mm.lazyFree page = false)
    (buffer : PointsTo v.kernel.space f v.mem .write start.toNat bytes)
    (size : count.toNat = bytes.length)
    (asked : goal.allowed (v.asked i (readRequest fd count)).trace)
    (due : ∀ w, W.Reachable (v.asked i (readRequest fd count)).trace w →
      W.describes w i (readRequest fd count) ∧ (goal.mayWait ∨ W.willReply w i (readRequest fd count)))
    (offered : ∀ w, W.Reachable (v.asked i (readRequest fd count)).trace w →
      ∃ w2, W.Replies w i (readRequest fd count) ⟨0xfffffffffffffff7#64,[[]],none⟩ w2)
    (answered : ∀ a w w2, W.Reachable (v.asked i (readRequest fd count)).trace w →
      W.Replies w i (readRequest fd count) a w2 →
      let after := v.answered i (readRequest fd count) a
      goal.allowed after.trace ∧ a.signal = none ∧
        ∃ data : List Byte, a.outputs = [data] ∧ data.length ≤ count.toNat ∧
          Resumed Q (returned u a.result) {after with mem := v.kernel.space.store v.mem start.toNat data}) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp t.rax passes rfl ?_
  obtain ⟨number, rfl, rfl, rfl, low⟩ := t
  rw [dispatch, callNumber, number]
  refine toWord_wp (perform_wp (use := .outReceived 2) (size ▸ refuses_held buffer :) ?_)
  erw [send_read low active file]
  have grant := grants_one (S := S) buffer
  rw [← size] at grant
  have granted := grant.pin (pins := []) rfl
  refine ⟨grant,fun seen same => ?_⟩
  let descriptor := Param.int.truncate (u.gpr.get .rdi)
  let args := readArgs descriptor (u.gpr.get .rsi) (u.gpr.get .rdx)
  have ebad : wellFormedReply anyResult args ⟨0xfffffffffffffff7#64,[[]],none⟩ = true := by
    change ((0 ≤ᵇ (u.gpr.get .rdx).toNat) && true && true && true && true) = true
    simp [leb_iff]
  unfold keepingPromises
  split
  all_goals
    refine ⟨⟨granted,id⟩,?_⟩
    simp only [KernelProg.bind,plain.singleThreaded,plain.stores.1,sendAndReceive,Result.interruptible,Bool.not_false,Bool.and_true,↓reduceIte]
    have still : expose i v.kernel = v.kernel := ite_eq_left (beq_iff_eq.2 plain.single)
    refine ⟨?_,?_⟩
    · rw [still]; exact ⟨granted,id⟩
    simp only [KernelProg.bind,plain.uncut,still, Bool.false_eq_true,↓reduceIte]
    have clear : {v.kernel with readings := []} = v.kernel := by rw [← plain.unread]
    have kind (rs : List Reading) : (({v.kernel with readings := rs}.since i v.kernel.fds).fdInfo
        (Param.int.truncate (u.gpr.get .rdi)).toNat).kind = none := file.1
    refine ⟨⟨asked, granted, fun _ => switchTo_alone plain.stores.2⟩,plain.calm, fun w path => ⟨due w path,?_,?_⟩⟩
  case isTrue.refine_2.refine_1 =>
    intro due
    obtain ⟨w2,reply⟩ := offered w path
    refine ⟨_,v.kernel,w2,?_,reply⟩
    have ok := ebad
    unfold args descriptor at ok
    simp [admitIf,ok,orRefusal,setReading,plain.unread,Reading.fits,Reading.kind,kind,clear]
  case isFalse.refine_2.refine_1 =>
    intro due
    obtain ⟨w2,reply⟩ := offered w path
    refine ⟨_,v.kernel,w2,?_,reply⟩
    have ok := ebad
    unfold args descriptor at ok
    have success := readDenied (start := u.gpr.get .rsi) (count := u.gpr.get .rdx) file
    unfold readFilter at success
    simp only [setReading,admitIf_some.mpr ⟨ok,rfl⟩,Option.bind_some]
    simp only [orRefusal,success]
    simp [orRefusal,plain.unread,Reading.fits,Reading.kind,kind,clear,admitIf]
  all_goals
    intro a state w2 admit reply
    obtain ⟨y,valid,h⟩ := Option.bind_eq_some_iff.mp admit
  case' isFalse.refine_2.refine_2 =>
    obtain ⟨z,earlier,other⟩ := Option.bind_eq_some_iff.mp valid
    have eq : z = y := by
      simp only [orRefusal,admitIf] at other
      split at other
      · exact Option.some.inj other
      · split at other
        · exact Option.some.inj other
        · contradiction
    subst y
    clear valid
    have valid := earlier
  all_goals
    obtain ⟨_,rfl⟩ := admitIf_some.mp valid
    simp [admitIf,orRefusal,setReading,plain.unread,Reading.fits,Reading.kind,kind,clear] at h
    subst state
    obtain ⟨allowed,quiet,data,outputs,le,post⟩ := answered a w w2 path reply
    refine ⟨⟨allowed,granted,fun _ => switchTo_alone plain.stores.2⟩,?_⟩
    have scatterOne (otherwise : M SyscallReply) :
        unmarshal (readArgs (Param.int.truncate (u.gpr.get .rdi)) (u.gpr.get .rsi) (u.gpr.get .rdx)) otherwise (some a) =
          .ask (.store (u.gpr.get .rsi) data) (fun _ => .ret a) := by
      simp only [unmarshal,outputs,readArgs,List.filterMap_cons,lentWord]
      conv => rhs; rw [← List.take_of_length_le le]
      rfl
    simp only [KernelProg.bind,scatterOne]
    have shorter : (bytes.take data.length).length = data.length := by
      rw [List.length_take,Nat.min_eq_left (Nat.le_trans le (Nat.le_of_eq size))]
    have piece := buffer.take data.length
    have pinned := grants_one (S := S) piece
    have writes := piece.writes
    rw [shorter] at pinned writes
    refine ⟨pinned,?_,?_⟩
    · rw [View.loc,Buffer.loc_eq]; exact writes
    simp only [View.loc,Buffer.loc_eq,KernelProg.bind,KernelProg.interpret,quiet]
    let after := v.answered i (readRequest (Param.int.truncate (u.gpr.get .rdi)) (u.gpr.get .rdx)) a
    refine finish_wp (S := S) (u := u) (v := {after with mem := v.kernel.space.store v.mem (u.gpr.get .rsi).toNat data})
      (result := a.result) plain ?_ post
    exact granted

end X86.User.Linux
