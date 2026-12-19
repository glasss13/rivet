module
public import Rivet.Machine.Fresh

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {α β : Type} {v : V}

structure Clear (x : State) : Prop where
  alone : x.alone
  seeds : x.seeds = []
  faults : x.expectedFaults = []

inductive Checked (P : α → V → Prop) (E : Errno → V → Prop) : M α → V → Prop where
  | done {a v} (post : P a v) : Checked P E (.ret a) v
  | error {e v} (post : E e v) : Checked P E (.exit (.fail e)) v
  | update {g k v} (safe : Clear (g v.kernel)) (next : Checked P E (k v.kernel) {v with kernel := g v.kernel}) :
      Checked P E (.ask (.getModify g) k) v
  | choice {c : KernelChoice} {k v} (safe : Clear v.kernel)
      (next : ∀ a, c.allows a → Checked P E (k a) v) : Checked P E (.ask (.choose c) k) v
  | notice {n k v} (safe : Clear v.kernel)
      (next : Checked P E (k ()) (v.note (.notice 0 n))) : Checked P E (.ask (.notify n) k) v

namespace Checked
variable {P : α → V → Prop} {E : Errno → V → Prop} {m : M α}

theorem bind {f : α → M β} {Q : β → V → Prop}
    (h : Checked (fun a v => Checked Q E (f a) v) E m v) :
    Checked Q E (m >>= f) v := by
  induction h with
  | done h => exact h
  | error h => exact .error h
  | update ok _ ih => exact .update ok ih
  | choice ok _ ih => exact .choice ok ih
  | notice ok _ ih => exact .notice ok ih

theorem attempt {Q : OrError α → V → Prop}
    (h : Checked (fun a => Q (.ok a)) (fun e => Q (.error e)) m v) :
    Checked Q E m.attempt v := by
  induction h with
  | done h => exact .done h
  | error h => exact .done h
  | update ok _ ih => exact .update ok ih
  | choice ok _ ih => exact .choice ok ih
  | notice ok _ ih => exact .notice ok ih

theorem sound {S : Scope} {X : Context} {exit : Exit} {Q} {k : U64 → M UserRegs} {m : M U64}
    (h : Checked (fun a v => KernelProgWp X.footprint S.linux (outputWorld X.initial) (spec exit) 0 Q (k a) [] v)
      (fun e v => KernelProgWp X.footprint S.linux (outputWorld X.initial) (spec exit) 0 Q (k (negErrno e)) [] v) m v) :
    KernelProgWp X.footprint S.linux (outputWorld X.initial) (spec exit) 0 Q
      ((toWord (m.interpret checkedRequest)).bind k) [] v := by
  induction h with
  | done h => exact h
  | error h => exact h
  | update safe _ ih =>
    refine ⟨⟨rfl,fun _ => switchTo_alone safe.alone⟩,get_wp rfl ?_⟩
    simp only [KernelProg.bind,safe.seeds,safe.faults,List.all_nil,Bool.and_self,demand,↓reduceIte]
    exact ih
  | choice safe _ ih =>
    intro a allowed
    refine get_wp rfl ?_
    simp only [KernelProg.bind,safe.seeds,safe.faults,List.all_nil,Bool.and_self,demand,↓reduceIte]
    exact ih a allowed
  | notice safe _ ih =>
    refine ⟨trivial,get_wp rfl ?_⟩
    simp only [KernelProg.bind,View.note,safe.seeds,safe.faults,List.all_nil,Bool.and_self,demand,↓reduceIte]
    exact ih

end Checked

structure Retains (x y : MmState) : Prop where
  files : y.files = x.files
  shared : y.shared = x.shared
  cache : y.pageCache = x.pageCache
  faults : y.expectedFaults = x.expectedFaults
  heap : y.startBrk = x.startBrk
  brk : y.brk = x.brk

variable {size prot : U64} {P : U64 → V → Prop} {E : Errno → V → Prop}

def Granted (v : V) (size prot : U64) (P : U64 → V → Prop) :=
  ∀ (p : PageRange) (y : MmState), Grant v.kernel.mm p → 0 < p.count → p.count = pagesFor size.toNat →
    Retains v.kernel.mm y → y.pages = freshPages p prot v.kernel.mm →
    y.nextFrame = v.kernel.nextFrame + p.count → P p.address {v with kernel.mm := y}

def Refused (v : V) (E : Errno → V → Prop) :=
  ∀ (e : Errno) (y : MmState) (n : Option Notice), syscallError (negErrno e) = true →
    Retains v.kernel.mm y → y.pages = v.kernel.pages → y.nextFrame = v.kernel.nextFrame →
    E e {v with kernel.mm := y, trace := withNotice 0 v.trace n}

theorem mappedRange {x : State} {page : Nat} {cause : SyscallArgs} {hint p : PageRange}
    (place : (AllocRequest.map cause nowhere nowhere hint (some anywhere)).outcome x (.allow page) = some p) :
    Grant x.mm p ∧ p.count = hint.count := by
  rw [AllocRequest.outcome,Option.filter_eq_some_iff,Option.some.injEq] at place
  obtain ⟨rfl,allowed⟩ := place
  simp only [AllocRequest.place,AllocRequest.inRoom,AllocRequest.fits,State.fits,
    Bool.and_eq_true,leb_iff,anywhere,PageRange.stop] at allowed
  obtain ⟨⟨⟨⟨pos,low⟩,_,free⟩,_⟩,_⟩ := allowed
  refine ⟨⟨pos,low,?_⟩,rfl⟩
  intro i inside
  have h := List.all_eq_true.mp free i inside
  simp [PageRange.contains,nowhere,PageRange.stop,ltb_iff] at h
  rcases h with ⟨j,⟨_,rfl⟩,_,lt⟩|h
  · exact False.elim (Nat.not_lt_zero _ lt)
  exact h

theorem allocatePages {addr : U64} (safe : Clear v.kernel) (files : v.kernel.files = []) (cause : SyscallArgs)
    (positive : size ≠ 0#64)
    (yes : Granted v size prot P) (no : Refused v E) :
    Checked P E (mapWithin .any cause (some anywhere) (.of addr size) prot (fun _ => ENOMEM)) v := by
  let hint := PageRange.of addr size
  let want := AllocRequest.map cause nowhere nowhere hint (some anywhere)
  refine .choice safe fun a _ => ?_
  have lift (x : MmState) : liftStack nowhere.contains x = x := by
    simp [liftStack,nowhere,PageRange.contains,PageRange.stop,ltb_iff]
  let verdict := Allocator.any.answer v.kernel want a
  have decide : settle .any (fun _ => want) a v.kernel = ⟨verdict,want.outcome v.kernel verdict⟩ := rfl
  refine .update ?_ ?_ <;>
    simp only [KernelProg.bind,show PageRange.of addr size = hint from rfl,
      show AllocRequest.map cause nowhere nowhere hint (some anywhere) = want from rfl,decide,
      show want.removed = nowhere from rfl,lift]
  · constructor
    · exact safe.alone
    · exact safe.seeds
    · cases want.outcome v.kernel verdict <;> exact safe.faults
  cases verdict with
  | allow page =>
    cases granted : want.outcome v.kernel (.allow page) with
    | none => exact .error (no ENOMEM _ none (by decide) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl)
    | some p =>
      have grant := mappedRange granted
      simp only [releaseFileMaps,files,List.filter_nil,List.map_nil]
      refine .update ⟨safe.alone,safe.seeds,safe.faults⟩ (.done (yes p _ grant.1 ?_ grant.2
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl))
      rw [grant.2]
      change 0 < pagesFor size.toNat
      have pos : 0 < BitVec.toNat size := by bv_omega
      simp only [pagesFor,pageBytes,Bits.toNat]; omega
  | refuse err =>
    refine .notice ⟨safe.alone,safe.seeds,safe.faults⟩ (.error ?_)
    refine no _ _ (some _) ?_ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl
    change syscallError (negErrno ((Option.filter (ENOMEM :: v.kernel.mm.mapErrors cause).contains
      (some err)).getD ENOMEM)) = true
    simp only [Option.filter_some]
    split
    next h =>
      simp only [Option.getD_some]
      simp [MmState.mapErrors,mapDenied] at h
      split at h <;> simp at h <;> rcases h with rfl|h <;> first | decide | skip
      all_goals rcases h with rfl|h <;> first | decide | skip
      all_goals rcases h with rfl|rfl <;> decide
    rfl

theorem anonymousPages {addr fd offset : U64} (cause : SyscallArgs)
    (safe : Clear v.kernel) (files : v.kernel.files = [])
    (valid : isProtection prot = true) (low : addr.toNat < 2^47)
    (yes : Granted v size prot P) (no : Refused v E) :
    Checked P E (mmap .any cause addr size prot 34#64 fd offset) v := by
  have denied (e : Errno) (h : syscallError (negErrno e) = true) : E e v :=
    no e v.kernel.mm none h ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl
  rw [mmap]
  by_cases mis : misaligned offset = true
  · simp only [failIf,mis,Linux.when,↓reduceIte]
    exact .error (denied EINVAL (by decide))
  have demandOk : (isProtection prot && !(has 34#64 (MAP_FIXED ||| MAP_FIXED_NOREPLACE) && isErrno addr)
      && (has 34#64 MAP_HUGETLB || !has 34#64
        (MAP_GROWSDOWN ||| flagIf (34#64 &&& MAP_TYPE == MAP_DROPPABLE) MAP_LOCKED))) = true := by
    rw [valid]; rfl
  simp only [failIf,mis,Linux.when,↓reduceIte,demandOk,demand]
  refine Checked.bind (.done (Checked.bind (.done ?_)))
  change Checked P E (mapAnonymous .any cause 34#64 addr size prot >>= _) v
  refine Checked.bind ?_
  rw [mapAnonymous]
  refine Checked.bind (.update safe (.done ?_))
  have high : v.kernel.isHigh (.of addr size) = false := by
    have lt : pageOf addr < userPages := by unfold pageOf userPages pageBytes; omega
    simp [State.isHigh,PageRange.of]
    exact fun _ => Bool.eq_false_iff.mpr (fun h => Nat.not_le.mpr lt (leb_iff.mp h))
  have fixed : has 34#64 (MAP_FIXED ||| MAP_FIXED_NOREPLACE) = false := rfl
  simp only [high,fixed,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_and]
  by_cases empty : size = 0#64
  · rw [empty]
    refine .choice safe fun e h => .error (denied e ?_)
    change (EINVAL :: mapDenied).contains e = true at h
    simp [mapDenied] at h
    rcases h with rfl|rfl|rfl <;> decide
  simp only [show (size == 0#64) = false from beq_eq_false_iff_ne.mpr empty,Linux.when,Bool.false_eq_true,↓reduceIte]
  refine Checked.bind (.done ?_)
  by_cases large : tooLarge size = true <;> simp only [large,↓reduceIte]
  · refine .choice safe fun e h => .error (denied e ?_)
    change (ENOMEM :: mapDenied).contains e = true at h
    simp [mapDenied] at h
    rcases h with rfl|rfl|rfl <;> decide
  refine Checked.bind (.done (Checked.bind (.done (Checked.bind (.done ?_)))))
  have room : v.kernel.roomFor (.of addr size) = anywhere := by simp [State.roomFor,high]
  simp only [room]
  exact allocatePages (v := v) (prot := prot) (size := size) safe files cause empty (fun p y g pos count keep pages next =>
    .done (yes p y g pos count keep pages next)) no

theorem mmap_wp {S : Scope} {X : Context} {exit : Exit} {Q} {u : UserRegs}
    (safe : Clear v.kernel) (files : v.kernel.files = [])
    (passes : (v.kernel.task 0).seccomp.Passes .mmap)
    (num : u.gpr.get .rax = 9#64) (hint : (u.gpr.get .rdi).toNat < 2^47)
    (len : u.gpr.get .rsi = size) (rights : u.gpr.get .rdx = prot) (valid : isProtection prot = true)
    (flags : u.gpr.get .r10 = 34#64)
    (yes : Granted v size prot (fun a w => KernelProgWp X.footprint S.linux (outputWorld X.initial)
      (spec exit) 0 Q (syscallReturn 0 u a) [] w))
    (no : Refused v (fun e w => KernelProgWp X.footprint S.linux (outputWorld X.initial)
      (spec exit) 0 Q (syscallReturn 0 u (negErrno e)) [] w)) :
    KernelProgWp X.footprint S.linux (outputWorld X.initial) (spec exit) 0 Q (syscall .any S 0 u) [] v := by
  refine systemCall_wp num passes rfl ?_
  rw [dispatch,callNumber,num]
  let cause : SyscallArgs := ⟨.mmap, syscallArgs u⟩
  change KernelProgWp _ _ _ _ _ _
    ((toWord (remapping 0 (fun _ => if has (u.gpr.get .r10) MAP_FIXED then
      .of (u.gpr.get .rdi) (u.gpr.get .rsi) else nowhere)
        (populating (u.gpr.get .rsi) (mmap .any cause (u.gpr.get .rdi) (u.gpr.get .rsi)
          (u.gpr.get .rdx) (u.gpr.get .r10) (u.gpr.get .r8) (u.gpr.get .r9))))).bind
          (syscallReturn 0 u)) [] v
  rw [flags,len,rights,remapping,changingSpace]
  refine Checked.sound (X := X) (.bind (.update ⟨safe.alone,safe.seeds,safe.faults⟩ (.done ?_)))
  unfold ensuring
  refine Checked.bind (.attempt ?_)
  rw [populating]
  refine Checked.bind (anonymousPages cause ⟨safe.alone,safe.seeds,safe.faults⟩ files valid hint ?_ ?_)
  · intro p y grant positive count keep pages next
    refine Checked.bind ?_
    rw [demandCopiesStay]
    refine Checked.bind (.update ⟨safe.alone,safe.seeds,keep.faults.trans safe.faults⟩ (.done ?_))
    refine Checked.bind (.update ⟨safe.alone,safe.seeds,keep.faults.trans safe.faults⟩ (.done ?_))
    have empty : y.files = [] := keep.files.trans files
    simp only [empty,List.all_nil,demand,↓reduceIte]
    refine .done (.done (.update ⟨safe.alone,safe.seeds,keep.faults.trans safe.faults⟩ (.done ?_)))
    exact yes p _ ⟨grant.positive,grant.low,grant.free⟩ positive count
      ⟨keep.files,keep.shared,keep.cache,keep.faults,keep.heap,keep.brk⟩ pages next
  intro err y n allowed keep pages next
  refine .update ⟨safe.alone,safe.seeds,keep.faults.trans safe.faults⟩ (.error ?_)
  exact no err _ n allowed ⟨keep.files,keep.shared,keep.cache,keep.faults,keep.heap,keep.brk⟩ pages next

theorem Retains.plain {x : State} {y : MmState} (h : Retains x.mm y) (idle : x.Plain 0) :
    State.Plain {x with mm := y} 0 := by
  have old := idle.privateExit
  exact ⟨idle.single,idle.alive,idle.going,
    ⟨old.alone,h.files.trans old.files,h.shared.trans old.shared,h.cache.trans old.cache,
      old.prompt,old.child,old.robust,old.thread⟩,idle.noSequences,idle.held,idle.own,idle.uncut,
    idle.unwoken,idle.root,idle.unread⟩

theorem Retains.system {x : State} {y : MmState}
    (h : Retains x.mm y) (before : System x)
    (active : ∀ page, y.lazyFree page = false) (null : y.pages.get 0 = none) :
    System {x with mm := y} :=
  ⟨before.pid,before.passes,before.inherited,active,before.seeds,h.faults.trans before.faults,null⟩

theorem Retains.kernel {x : State} {y : MmState} {s t : Rivet.Kernel}
    (h : Retains x.mm y) (before : s = observeKernel x) (perm : t.access = rights y.pages)
    (tid : t.tid = s.tid) (heap : t.breakStart = s.breakStart) (brk : t.programBreak = s.programBreak) :
    t = observeKernel {x with mm := y} := by
  subst s
  cases t
  simp only [observeKernel] at *
  subst_vars
  rw [h.heap,h.brk]
  rfl

theorem mappedActive {x y : MmState} {p : PageRange} (active : ∀ page, x.lazyFree page = false)
    (pages : y.pages = freshPages p prot x) (page : Nat) : y.lazyFree page = false := by
  rw [MmState.lazyFree,pages,freshPages_get]
  split
  · simp [mappingOf]
  exact active page

end Rivet.Internal
