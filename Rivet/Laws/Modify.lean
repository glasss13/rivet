module
public import Rivet.Laws.Integer
import Rivet.Machine.Start
public import Rivet.Machine.Modify

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem lockedUpdate {env : WpEnv} {r : Regs} {x : InstrState} {p : U64} {addr : Insn.Address}
    {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (plain : Plain x.saved.user) (rst : env.Restarts x) (o : Ordinary env.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : Insn.effectiveAddress addr env.env r = .ret (p,r))
    (low : p.toNat + n ≤ 2^47) (aligned : p.toNat % n = 0)
    {old : Bits (8*n)} (held : PointsTo env.space env.footprint x.mem .write p.toNat old.toBytes)
    {f : Bits (8*n) → Bits (8*n)} {Q}
    (k : Q old r {x with mem := env.space.store x.mem p.toNat (f old).toBytes}) :
    env.Runs (Insn.modifyMem .locked addr f) r x Q := by
  have size : old.toBytes.length = n := by rw [length_toBytes]; omega
  have within : Sem.crossesLine p.toNat n = false := by
    simp only [Sem.crossesLine,Physical.within,lineBytes,Bool.not_eq_false',leb_iff]
    rcases width with rfl | rfl | rfl | rfl <;> omega
  have linear : Insn.linearStart addr env.env r = .ret (p,r) := by
    refine bind_done rfl (bind_done ptr ?_)
    simp only [o.start,flat,BitVec.zero_add]
    rfl
  let loc := env.space.loc .write p.toNat old.toBytes.length
  have length : loc.length = n :=
    (List.length_map (f := x.mem.get) (as := loc)).symm.trans ((congrArg List.length held.values).trans size)
  have base : loc.headD 0 % 64 = p.toNat % 64 := by
    obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show old.toBytes.length ≠ 0 by omega)
    have pos : 0 < old.toBytes.length := by omega
    obtain ⟨a,found,_⟩ := held.at pos
    rw [Nat.add_zero] at found
    unfold loc
    rw [eq,AddressSpace.loc_succ found]
    obtain ⟨page,_,offset⟩ := AddressSpace.mapping_of_address found
    change a % 64 = _
    rw [← offset]
    unfold pageBytes
    rw [Nat.add_mod, Nat.mul_mod, show 4096 % 64 = 0 by decide, Nat.mul_zero,Nat.zero_mod,
      Nat.zero_add,Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 4096)]
  have note : Sem.noteBusLock (loc.headD 0) loc.length env.env r = .ret ((),r) := by
    have fit : Sem.crossesLine (loc.headD 0) loc.length = false := by
      rw [length,Sem.crossesLine,Physical.within,show lineBytes = 64 from rfl,base]
      exact within
    have ok : Physical.aligned (loc.headD 0) loc.length = true := by
      rw [Physical.aligned,base,length,beq_iff_eq]
      rcases width with rfl | rfl | rfl | rfl <;> omega
    rw [Sem.noteBusLock,fit,ok]
    rfl
  have div : 8*n / 8 = n := by omega
  unfold Insn.modifyMem
  simp only [beq_self_eq_true,↓reduceIte,div]
  have located {P : Loc → Regs → InstrState → Prop} (h : P loc r x) :
      env.Runs (Insn.locateLocked addr n) r x P := by
    refine .bind (.done linear ?_)
    rw [within]
    exact .bind (.done ptr (.slot (by omega) o plain rst held size low (Names.flat flat) h))
  refine .bind (located ?_)
  refine .bind (.done rfl (.bind (.done (when_done note) (.lift ?_))))
  refine ⟨permits_loc,held.writes,fun seen same => ?_⟩
  have value : Bits.zext (8*n) (seen.read (8*loc.length) loc) = old := by
    rw [length,Contents.read,List.map_congr_left (fun a h => same a (held.allows h).1),
      held.values,ofBytes_toBytes]
    simp [Bits.zext]
  have placed : loc.place (Bits.zext (8*loc.length) (f old)) = loc.zip (f old).toBytes := by
    rw [length]
    simp only [Bits.zext,BitVec.setWidth_eq]
    apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,length,div]
  change Q (Bits.zext (8*n) (seen.read (8*loc.length) loc)) r (x.write (loc.place
    (Bits.zext (8*loc.length) (f (Bits.zext (8*n) (seen.read (8*loc.length) loc))))))
  rw [value,placed]
  have sameSize : (f old).toBytes.length = old.toBytes.length := by rw [length_toBytes,length_toBytes]
  rw [AddressSpace.store,sameSize] at k
  exact k

theorem lockedWord {env : WpEnv} {r : Regs} {x : InstrState} {p : U64} {addr : Insn.Address}
    (w : Size) (plain : Plain x.saved.user) (rst : env.Restarts x) (o : Ordinary env.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : Insn.effectiveAddress addr env.env r = .ret (p,r))
    (low : p.toNat + w.bytes ≤ 2^47) (aligned : p.toNat % w.bytes = 0)
    {old : Bits w.bits} (held : PointsTo env.space env.footprint x.mem .write p.toNat old.toBytes)
    {f : Bits w.bits → Bits w.bits} {Q}
    (k : Q old r {x with mem := env.space.store x.mem p.toNat (f old).toBytes}) :
    env.Runs (Insn.modifyMem .locked addr f) r x Q := by
  cases w <;> exact lockedUpdate (by decide) plain rst o flat ptr low aligned held k

structure Update (env : WpEnv) (r : Regs) (x : InstrState) (addr : Insn.Address)
    (p : U64) (w : Size) (old : Bits w.bits) : Prop where
  saved : Ordinary env.config x.saved
  restart : env.Restarts x
  ordinary : Ordinary env.config r
  flat : Segmentation.longModeBase r addr.seg = 0#64
  pointer : Insn.effectiveAddress addr env.env r = .ret (p,r)
  low : p.toNat + w.bytes ≤ 2^47
  apart : env.space.Apart
  read : PointsTo env.space env.footprint x.mem .read p.toNat old.toBytes
  write : PointsTo env.space env.footprint x.mem .write p.toNat old.toBytes

variable {env : WpEnv} {r : Regs} {x : InstrState} {addr : Insn.Address}
  {p : U64} {w : Size} {old : Bits w.bits}

theorem Update.modify (u : Update env r x addr p w old)
    {lock : Insn.Lock} (aligned : lock = .locked → p.toNat % w.bytes = 0)
    {f : Bits w.bits → Bits w.bits} {Q}
    (k : Q old r {x with mem := env.space.store x.mem p.toNat (f old).toBytes}) :
    env.Runs (Insn.modifyMem lock addr f) r x Q := by
  cases lock
  case locked => exact lockedWord w u.saved.user u.restart u.ordinary u.flat u.pointer u.low (aligned rfl) u.write k
  cases w <;> exact .overwrite (by decide) u.saved.user u.restart u.ordinary u.flat u.pointer u.low
    u.apart u.read u.write k

theorem Update.early (u : Update env r x addr p w old)
    {lock : Insn.Lock} {flags : Bits w.bits → Sem Unit} {Q}
    (redo : ∀ P : Unit → Regs → InstrState → Prop,
      (∀ f : Flags, env.Restarts {x with saved := {x.saved with flags := f}} →
        P () {r with flags := f} {x with delayed := true}) →
      env.Runs (flags old) r {x with delayed := true} P)
    (k : Q () r x) : env.Runs (Insn.memFlagsFirst addr flags lock) r x Q := by
  cases lock
  case locked => exact k
  cases w <;> exact .earlyFlags (by decide) u.saved u.restart u.ordinary u.flat u.pointer u.low
    u.read u.write redo k

theorem updateAt {c : Changes} {t : MachineState} {s : MachineState} {pc : U64} {bs : List Byte} {i : Instr} {d : Displacement}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs i) (low : pc.toNat + bs.length ≤ 2 ^ 47) (valid : d.valid)
    (w : Size) (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (inv : Flags → Prop)
    (direction : ∀ f, inv f → f.df = false)
    (start : ∀ f : Flags, f.df = false → f.cf = s.carryFlag → f.zf = s.zeroFlag →
      f.sf = s.signFlag → f.of = s.overflowFlag → inv f)
    (frame : t.SameExcept s c)
    (exec : ∀ {X a v}, Matches X s a v → ∀ fl, inv fl → ∀ fault j saved,
        let env : WpEnv := ⟨X.config,v.kernel.space,X.footprint,fault,⟨X.config.cfg.cpu j,saved⟩⟩
        let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
        let old := (readLittleEndian s.memory p w.bytes).setWidth w.bits
        (∀ f : Flags, inv f → env.Restarts ⟨{saved with flags := f},v.mem,false⟩) →
        ∀ r : Regs, intRegs r.user = {a.toIntRegs with flags := fl, rip := pc + BitVec.ofNat 64 bs.length} →
        Update env r ⟨saved,v.mem,false⟩ d.address p w old →
        env.Runs i.dispatch r ⟨saved,v.mem,false⟩ fun _ r' y =>
          y.saved = saved ∧ ∃ b, r' = withIntRegs r b ∧ Matches X t {a with toIntRegs := b} {v with mem := y.mem}) :
    Reaches s c (· = t) := by
  let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
  constructor
  · intro X a v m
    let R : Continue := fun b y => ∃ f : Flags, inv f ∧ b = {a with flags := f} ∧ y = v
    refine .retry R (Running X s c _)
      ⟨a.flags,start _ m.forward m.cf m.zf m.sf m.ov,rfl,rfl⟩ ?_ (fun _ _ h => .done h)
    rintro σ plan ix endAt next _ good again b y ⟨fl,ok,rfl,hy⟩
    subst y
    have orig := m.fetch location fetched decoded low
    refine .compute (insn := i) (next := pc + BitVec.ofNat 64 bs.length)
      ⟨orig.code,orig.low,orig.decodes,orig.next,fun _ _ _ => rfl⟩ ?_
    intro fault j saved env o initial rst retry r ord now
    let s' := {s with zeroFlag := fl.zf, carryFlag := fl.cf, signFlag := fl.sf, overflowFlag := fl.of}
    have df : fl.df = false := direction fl ok
    have m' : Matches X s' {a with flags := fl} v :=
      ⟨⟨m.apart,m.low,m.byte⟩,m.pc,m.regs,rfl,rfl,rfl,rfl,m.fs,m.xmm,m.files,m.system,df⟩
    have ptr := Displacement.effective (env := env.env) m' valid r (congrArg Visible.toIntRegs now)
    have atPtr : d.pointer s' (pc + BitVec.ofNat 64 bs.length) = p := by cases d <;> rfl
    rw [atPtr] at ptr
    have readable : permits s.kernel Access.readable p w.bytes := by
      obtain ⟨fits,per⟩ := permits_iff.mp writable
      refine permits_iff.mpr ⟨fits,fun q l h => ?_⟩
      have perm := per q l h
      cases e : s.kernel.access q <;> simp [e,Access.writable,Access.readable] at perm ⊢
    have bytes : Bits.toBytes ((readLittleEndian s.memory p w.bytes).setWidth w.bits) = stream s.memory p w.bytes := by
      rw [read_bytes _ _ (by cases w <;> decide)]
      cases w <;> simp [Size.bytes,Size.bits]
    have u : Update env r ⟨saved,v.mem,false⟩ d.address p w ((readLittleEndian s.memory p w.bytes).setWidth w.bits) :=
      ⟨o,rst,ord,d.flat r,ptr,writeLow m.toFlat w.bytes writable (by cases w <;> decide),m.apart,
       by rw [bytes]; exact m.bytes (k := .read) readable, by rw [bytes]; exact m.bytes (k := .write) writable⟩
    refine (exec m fl ok fault j saved (fun f h => retry f v.mem (again _ _ ⟨f,h,rfl,rfl⟩))
      r (congrArg Visible.toIntRegs now) u).mono ?_
    rintro _ _ _ ⟨same,b,rfl,h⟩
    refine ⟨same,b,r.vec,rfl,?_⟩
    rw [show r.vec = a.vec from congrArg Visible.vec now]
    exact next _ _ ⟨t,h,frame,rfl⟩
  · intro code stop
    simp [location] at stop

theorem modifyWord {s : MachineState} {pc : U64} {bs : List Byte} {i : Instr} {d : Displacement}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs i) (low : pc.toNat + bs.length ≤ 2 ^ 47) (valid : d.valid)
    (w : Size) (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (z : Bits w.bits) (flags : Flags) (inv : Flags → Prop)
    (direction : ∀ f, inv f → f.df = false)
    (start : ∀ f : Flags, f.df = false → f.cf = s.carryFlag → f.zf = s.zeroFlag →
      f.sf = s.signFlag → f.of = s.overflowFlag → inv f)
    (exec : let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
            let old := (readLittleEndian s.memory p w.bytes).setWidth w.bits
            ∀ {env r x}, Update env r x d.address p w old →
              (∀ g, g ≠ .fsBase → r.gpr.get (reg g) = s.registers g) → inv r.flags →
              (∀ f : Flags, inv f → env.Restarts {x with saved := {x.saved with flags := f}}) →
              ∀ Q : Unit → Regs → InstrState → Prop,
              (∀ f : Flags, f.df = false → f.cf = flags.cf → f.zf = flags.zf → f.sf = flags.sf → f.of = flags.of →
                Q () {r with flags := f} {x with mem := env.space.store x.mem p.toNat z.toBytes}) →
              env.Runs i.dispatch r x Q) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    Reaches s {memory := [Rivet.Internal.Region.written p w.bytes]} (· = {s with
      memory := s.memory.storeBytes p w.bytes (littleEndianAt z p)
      status := .running (pc + BitVec.ofNat 64 bs.length)
      zeroFlag := flags.zf, signFlag := flags.sf, carryFlag := flags.cf, overflowFlag := flags.of}) := by
  intro p
  refine updateAt location fetched decoded low valid w writable inv direction start ?_ ?_
  · have kept := writeKept w.bytes writable z
    exact ⟨kept.1,kept.2,kept.3,kept.4,kept.5,kept.6⟩
  intro X a v m fl ok fault j saved env _ _ retry r now u
  have gpr : r.gpr = a.gpr := congrArg IntRegs.gpr now
  have eq : r.flags = fl := congrArg IntRegs.flags now
  refine exec u (by rw [gpr]; exact m.regs) (eq.symm ▸ ok) retry _ ?_
  intro f forward cf zf sf ov
  refine ⟨rfl,{intRegs r.user with flags := f},rfl,?_⟩
  have done := m.toFlat.write (by cases w <;> decide) writable z
  rw [now]
  exact ⟨⟨done.apart,done.low,done.byte⟩,rfl,m.regs,zf,cf,sf,ov,m.fs,m.xmm,m.files,m.system,forward⟩

@[rivet] def alignedUpdate (lock : Insn.Lock) (p : U64) (w : Size) : Prop :=
  match lock with
  | .locked => p.toNat % w.bytes = 0
  | .unlocked => True

theorem alignedUpdate.locked {lock : Insn.Lock} (h : alignedUpdate lock p w) :
    lock = .locked → p.toNat % w.bytes = 0 := by
  rintro rfl
  exact h

theorem Contract.unaryStore (pc : U64) (w : Size) (op : Insn.UnaryOp) (lock : Insn.Lock)
    (d : Displacement) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.unary op w (.inPlace (.mem lock d.address)) .set)))
    (low : pc.toNat + bs.length ≤ 2^47) (valid : d.valid)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (aligned : alignedUpdate lock (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let a := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let z := op.apply a
    let flags := op.flags a z (branchFlags s)
    Reaches s {memory := [Rivet.Internal.Region.written p w.bytes]} (· = {s with
      memory := s.memory.storeBytes p w.bytes (littleEndianAt z p)
      status := .running (pc + BitVec.ofNat 64 bs.length)
      zeroFlag := flags.zf, signFlag := flags.sf, carryFlag := flags.cf, overflowFlag := flags.of}) := by
  intro p a z flags
  refine modifyWord location fetched decoded low valid w writable z flags
    (fun f => f.df = false ∧ (op ≠ .neg → f.cf = s.carryFlag))
    (fun _ h => h.1) (fun _ df cf _ _ _ => ⟨df,fun _ => cf⟩) ?_
  intro _ _ env r x u _ ok retry Q k
  refine .bind (.done rfl (.bind (u.early ?_ (.bind (u.modify aligned.locked ?_)))))
  · intro P yes
    refine .done rfl (yes _ (retry _ ⟨?_,?_⟩))
    · cases op <;> exact ok.1
    · intro ne
      cases op <;> first | exact ok.2 ne | contradiction
  refine .done rfl (k _ ?_ ?_ ?_ ?_ ?_)
  all_goals cases op <;> first | rfl | exact ok.1 | exact ok.2 nofun

theorem Contract.aluStore (pc : U64) (w : Size) (op : Insn.AluOp) (lock : Insn.Lock)
    (d : Displacement) (src : Input) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.alu op w (.inPlace (.mem lock d.address (src.testOperand w))) .set)))
    (low : pc.toNat + bs.length ≤ 2^47) (valid : d.valid) (source : src.valid)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (aligned : alignedUpdate lock (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let a := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let b := (src.read s.registers).setWidth w.bits
    let z := op.apply a b
    let flags := aluFlags op a b z
    Reaches s {memory := [Rivet.Internal.Region.written p w.bytes]} (· = {s with
      memory := s.memory.storeBytes p w.bytes (littleEndianAt z p)
      status := .running (pc + BitVec.ofNat 64 bs.length)
      zeroFlag := flags.zf, signFlag := flags.sf, carryFlag := flags.cf, overflowFlag := flags.of}) := by
  intro p a b z flags
  refine modifyWord location fetched decoded low valid w writable z flags (fun f => f.df = false)
    (fun _ h => h) (fun _ df _ _ _ _ => df) ?_
  intro _ _ env r x u regs df retry Q k
  have value : (src.testOperand w).read env.env r = .ret (b,r) := by
    unfold b
    cases src with
    | reg g => rw [Input.read,← regs g source]; rfl
    | imm => rfl
  refine .bind (.done rfl (.bind (.done value (.bind (u.early ?_ (.bind (u.modify aligned.locked ?_)))))))
  · intro P yes
    cases op
    case add | sub => exact .done rfl (yes _ (retry _ df))
    all_goals refine ⟨trivial,fun free _ => ?_⟩
    all_goals cases free
    all_goals first | exact yes _ (retry _ df) | exact ⟨trivial,fun _ _ => yes _ (retry _ df)⟩
  cases op
  case add | sub => exact .done rfl (k _ df rfl rfl rfl rfl)
  all_goals refine ⟨trivial,fun free _ => ?_⟩
  all_goals cases free
  all_goals first | exact k _ df rfl rfl rfl rfl | exact ⟨trivial,fun _ _ => k _ df rfl rfl rfl rfl⟩

theorem Contract.carryStore (pc : U64) (w : Size) (op : Insn.CarryOp) (lock : Insn.Lock)
    (d : Displacement) (src : Input) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.withCarry op w (.inPlace (.mem lock d.address (src.testOperand w))))))
    (low : pc.toNat + bs.length ≤ 2^47) (valid : d.valid) (source : src.valid)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (aligned : alignedUpdate lock (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let a := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let b := (src.read s.registers).setWidth w.bits
    let z := op.apply s.carryFlag a b
    let flags := op.flags a b z defaultFlags
    Reaches s {memory := [Rivet.Internal.Region.written p w.bytes]} (· = {s with
      memory := s.memory.storeBytes p w.bytes (littleEndianAt z p)
      status := .running (pc + BitVec.ofNat 64 bs.length)
      zeroFlag := flags.zf, signFlag := flags.sf, carryFlag := flags.cf, overflowFlag := flags.of}) := by
  intro p a b z flags
  refine modifyWord location fetched decoded low valid w writable z flags
    (fun f => f.df = false ∧ f.cf = s.carryFlag)
    (fun _ h => h.1) (fun _ df cf _ _ _ => ⟨df,cf⟩) ?_
  intro _ _ env r x u regs ok _ Q k
  have value : (src.testOperand w).read env.env r = .ret (b,r) := by
    unfold b
    cases src with
    | reg g => rw [Input.read,← regs g source]; rfl
    | imm => rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done value (.bind (u.modify aligned.locked ?_)))))))
  rw [ok.2]
  cases op <;> exact .done rfl (k _ ok.1 rfl rfl rfl rfl)

theorem Contract.notStore (pc : U64) (w : Size) (lock : Insn.Lock)
    (d : Displacement) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.not w (.inPlace (.mem lock d.address)))))
    (low : pc.toNat + bs.length ≤ 2^47) (valid : d.valid)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (aligned : alignedUpdate lock (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let a := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let z := ~~~a
    Reaches s {memory := [Rivet.Internal.Region.written p w.bytes]} (· = {s with
      memory := s.memory.storeBytes p w.bytes (littleEndianAt z p)
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  intro p a z
  refine modifyWord location fetched decoded low valid w writable z (branchFlags s)
    (fun f => f.df = false ∧ f.cf = s.carryFlag ∧ f.zf = s.zeroFlag ∧ f.sf = s.signFlag ∧ f.of = s.overflowFlag)
    (fun _ h => h.1) (fun _ df cf zf sf ov => ⟨df,cf,zf,sf,ov⟩) ?_
  rintro _ _ env r x u _ ⟨df,cf,zf,sf,ov⟩ _ Q k
  refine .bind (.done rfl (.bind (u.modify aligned.locked ?_)))
  exact k r.flags df cf zf sf ov

end Rivet.Internal
