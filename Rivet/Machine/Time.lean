module
public import Rivet.Machine.Calls

@[expose] public section
namespace X86.User.Linux
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {S : Scope} {start : U64} {bytes : List Byte}

abbrev timeRow := Signature.lockless .clock_gettime (.infallible .zero) [.flags 7, Checks.outTime (10^9)]

def timeArgs (clock start : U64) : List Marshalled :=
  [lentWord clock, ⟨.output 16,
    some (outWhole ⟨start,16,.write⟩ (fun b => b.isEmpty || (Checks.fraction 8 (10^9)).passes b)),none⟩]

def timeRequest (clock : U64) : Request := .syscall .clock_gettime [.value clock,.output 16] false

theorem time_find {a b : U64} {more : List U64} (valid : a.setWidth 32 ≤ 7#32) :
    Signature.find .clock_gettime (a :: b :: more) = some timeRow := by
  have ok : (Param.flags 7).accepts a = true := by
    change (a.setWidth 32 &&& ~~~7#32 == 0#32) = true
    have h : a.setWidth 32 &&& 7#32 = a.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change _ &&& (2^3-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
      exact Nat.lt_succ_of_le valid
    rw [← h,BitVec.and_assoc,BitVec.and_not_self]
    exact beq_iff_eq.mpr BitVec.and_zero
  have accepts : timeRow.accepts .clock_gettime (a :: b :: more) = true := by
    change (true && ((Param.flags 7).accepts a && true)) = true
    simp [ok]
  change (match timeRow.accepts .clock_gettime (a :: b :: more) with
    | true => some timeRow
    | false => some (Signature.lockless .clock_gettime (.noWait .zero) [.int,Checks.outTime (10^9)])) = _
  rw [accepts]

theorem send_time {x : State} {clock : U64} (nonzero : start ≠ 0#64) (low : start.toNat ≤ taskSize)
    (active : ∀ page, x.mm.lazyFree page = false) :
    (timeRow.invoke i x [clock,start] (timeRow.result.allows [clock,start])
      (marshalArg [clock,start])).bind (syscallReturn i u) =
      .ask (.pinLoose ⟨start,16,.write⟩) fun _ =>
      .ask (.unpin (·.kind == .write)) fun _ =>
      ((askUninterruptibly .clock_gettime (timeRow.result.allows [clock,start]) (timeArgs clock start)).bind
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (timeRow.mayRaise [])).toList).bind fun _ => .ret a.result).bind (syscallReturn i u) := by
  have pinned : pinData ⟨start,16,.write⟩ =
      .ask (.pinLoose ⟨start,16,.write⟩) (fun xs => .ret xs) := by
    simp only [pinData,demandUserStart,(leb_iff ..).2 low]
    rfl
  have pin : pinOutputs (timeArgs clock start) =
      .ask (.pinLoose ⟨start,16,.write⟩) (fun _ => .ret ()) := by
    change (forM (fun x => void (pinData x)) [⟨start,16,.write⟩]) = _
    rw [forM,pinned]
    rfl
  have marshalled : mapM (marshalArg [clock,start])
      (timeRow.params.zip [clock,start]) = .ret (timeArgs clock start) := by
    simp [marshalArg,timeRow,Signature.lockless,Param.isNull,Param.nullable,Checks.outTime,mapM,nonzero]
    rfl
  have fill (m : M SyscallReply) : fillingFreed x.mm (outputs (timeArgs clock start))
      (timeRow.filled (timeArgs clock start)) m = m := by
    have no (r : Buffer) : x.mm.freedUnder r = [] := List.filter_eq_nil_iff.mpr fun a _ => by simp [active]
    simp [fillingFreed,no]
  have ret {α β : Type} (a : α) (k : α → M β) : (KernelProg.ret a >>= k) = k a := rfl
  simp only [Signature.invoke,marshalled,ret,fill,pin]
  have table (m : M SyscallReply) : timeRow.onTable i x [clock,start] (timeArgs clock start) m = m := by
    simp only [Signature.onTable,Signature.onFiles]
    split
    · have empty (y : State) (n : Nat) (b : Bool) : timeRow.transferPromises y n b = [] := by
        unfold Signature.transferPromises
        dsimp only
        split <;> rfl
      simp only [keepingPromises,empty]
      rfl
    next h =>
      change (!x.lowestFds || true) ≠ true at h
      simp at h
  rw [table]
  have no : timeRow.result.refusable = false := rfl
  simp only [no,Bool.false_and,Bool.or_false]
  rfl


def epoch : SyscallReply := ⟨0#64,[List.replicate 16 0#8],none⟩
theorem timeOK {id : U64} {a : SyscallReply}
    (ok : wellFormedReply (timeRow.result.allows [id,start]) (timeArgs id start) a = true) :
    a.result = 0#64 ∧ ∃ data, a.outputs = [data] ∧ data.length = 16 ∧ (u64At data 8).toNat < 1000000000 := by
  have ⟨⟨⟨valid,count⟩,output⟩,_⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left
    (fun h => (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp)
  change (!isErrno a.result && (isErrno a.result || a.result == 0#64)) = true at valid
  have result : a.result = 0#64 := by
    cases h : isErrno a.result <;> simp [h] at valid
    exact valid
  change (1 == a.outputs.length) = true at count
  obtain ⟨data,out⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp count).symm
  refine ⟨result,data,out,?_⟩
  rw [out,result] at output
  change ((data.length ≤ᵇ 16 && (false || 16 ≤ᵇ data.length) && (false || data.length ≤ᵇ 16) &&
    (data.isEmpty || (Checks.fraction 8 (10^9)).passes data)) && true) = true at output
  simp [leb_iff,Checks.fraction,Check.passes,u64At] at output
  unfold u64At
  rcases output with ⟨h,empty|valid⟩
  · simp [empty] at h
  rw [List.take_take, Nat.min_self] at valid
  omega


theorem time_wp {clock : U64} (passes : (v.kernel.task i).seccomp.Passes .clock_gettime)
    (number : u.gpr.get .rax = 228#64)
    (valid : (u.gpr.get .rdi).setWidth 32 ≤ 7#32)
    (idEq : Param.int.truncate (u.gpr.get .rdi) = clock)
    (ptr : u.gpr.get .rsi = start)
    (nonzero : start ≠ 0#64) (low : start.toNat ≤ taskSize)
    (plain : v.kernel.Plain i) (active : ∀ page, v.kernel.mm.lazyFree page = false)
    (buffer : PointsTo v.kernel.space f v.mem .write start.toNat bytes)
    (size : bytes.length = 16)
    (asked : goal.allowed (v.asked i (timeRequest clock)).trace)
    (due : ∀ w, W.Reachable (v.asked i (timeRequest clock)).trace w →
      W.describes w i (timeRequest clock) ∧ (goal.mayWait ∨ W.willReply w i (timeRequest clock)))
    (offered : ∀ w, W.Reachable (v.asked i (timeRequest clock)).trace w →
      ∃ w2, W.Replies w i (timeRequest clock) epoch w2)
    (answered : ∀ (a : SyscallReply) w w2, W.Reachable (v.asked i (timeRequest clock)).trace w →
      W.Replies w i (timeRequest clock) a w2 →
      ∀ data, a.outputs = [data] → a.result = 0#64 → data.length = 16 →
      (u64At data 8).toNat < 1000000000 →
      let after := v.answered i (timeRequest clock) a
      goal.allowed after.trace ∧
        Resumed Q (returned u 0#64) {after with mem := v.kernel.space.store v.mem start.toNat data}) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp number passes rfl ?_
  rw [dispatch, callNumber, number]
  change KernelProgWp _ _ _ _ _ _ ((toWord (external i .clock_gettime
    [u.gpr.get .rdi,u.gpr.get .rsi,u.gpr.get .rdx,u.gpr.get .r10,u.gpr.get .r8,u.gpr.get .r9])).bind
    (syscallReturn i u)) [] v
  rw [external,time_find valid,ptr]
  refine toWord_wp (get_wp rfl ?_)
  have safe := refuses_held buffer
  rw [size] at safe
  show KernelProgWp _ _ _ _ _ _
    (KernelProg.bind (if (false || (_ && MmState.bufferMustFault _ _ || false)) = true
    then _ else _) _) _ _
  erw [safe,Bool.and_false]
  have grant := grants_one (S := S) buffer
  rw [size] at grant
  have granted := grant.pin (pins := []) rfl
  subst clock
  erw [send_time nonzero low active]
  refine ⟨grant,fun seen same => ?_⟩
  refine ⟨⟨asked,granted,fun _ => switchTo_alone plain.stores.2⟩,by change v.kernel.dying = false; simp [ThreadGroup.dying,plain.alive], fun w path => ⟨due w path,?_,?_⟩⟩
  · intro _
    obtain ⟨w2,reply⟩ := offered w path
    exact ⟨_,v.kernel,w2,admitIf_some.mpr ⟨rfl,rfl⟩,reply⟩
  intro a state w2 accepted reply
  obtain ⟨ok,rfl⟩ := admitIf_some.mp accepted
  have ⟨result,data,out,len,bound⟩ := timeOK ok
  obtain ⟨allowed,post⟩ := answered a w w2 path reply data out result len bound
  refine ⟨⟨allowed,granted,fun _ => switchTo_alone plain.stores.2⟩,?_⟩
  have scatterOne (otherwise : M SyscallReply) (id : U64) :
      unmarshal (timeArgs id start) otherwise (some a) =
        .ask (.store start data) (fun _ => .ret a) := by
    simp only [unmarshal,out,timeArgs,List.filterMap_cons,lentWord]
    conv => rhs; rw [← List.take_of_length_le (Nat.le_of_eq len)]
    rfl
  simp only [KernelProg.bind,scatterOne]
  have writes := buffer.writes
  rw [size] at writes
  rw [← len] at writes grant
  refine ⟨grant,?_,?_⟩
  · rw [View.loc,Buffer.loc_eq]; exact writes
  have quiet : a.signal.filter (timeRow.mayRaise []) = none := by cases a.signal <;> rfl
  simp only [View.loc,Buffer.loc_eq,quiet,result]
  let after := v.answered i (timeRequest (Param.int.truncate (u.gpr.get .rdi))) a
  exact finish_wp (S := S) (u := u) (v := {after with mem := v.kernel.space.store v.mem start.toNat data})
    (result := 0#64) plain granted post

end X86.User.Linux
