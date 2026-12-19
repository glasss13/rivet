module
public import Rivet.Laws.Block
public import Rivet.Machine.Branch
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [rivet] Insn.Cond.holds ExecutionStatus.running.injEq ExecutionStatus.exited.injEq

@[rivet ↓] theorem holds_le (f : Flags) :
    Insn.Cond.lessOrEqual.holds f = (f.sf != f.of || f.zf) :=
  Bool.or_comm _ _

@[rivet ↓] theorem holds_gt (f : Flags) :
    Insn.Cond.greater.holds f = (f.sf == f.of && !f.zf) :=
  Bool.and_comm _ _

@[rivet] theorem msb_eq {n} (x : BitVec n) : Bits.msb x = x.msb :=
  (BitVec.msb_eq_getLsbD_last x).symm

theorem distinct {r g : Rivet.Reg} : reg r = reg g ↔ r = g := by
  cases r <;> cases g <;> decide

theorem setReg {s : MachineState} {a : Visible} {v X} (m : Matches X s a v)
    (g : Rivet.Reg) (val : U64) (f : Flags) (pc : U64) :
    ∀ r, r ≠ Rivet.Reg.fsBase →
      (IntRegs.mk (a.gpr.set (reg g) val) pc f).gpr.get (reg r) =
      (s.writeRegister g val).registers r := by
  intro r ne
  simp only [MachineState.writeRegister, Table.get_set', distinct, m.regs _ ne]

def defaultFlags : Flags := .ofBits 0#64

attribute [rivet] Insn.UnaryOp.apply Insn.UnaryOp.flags Width.size Width.bits Width.bytes Size.bytes

@[rivet] def written (w : Size) (old : U64) (x : Bits w.bits) :=
  if w.bits < 32 then Bits.splice old 0 x else x.setWidth 64

attribute [rivet] Bits.splice Bits.ofBool Size16Up.bits Size16Up.size

theorem computes_unary {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {w : Size} {op : Insn.UnaryOp} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let y := op.apply x
         Q {a.set (reg g) (written w (a.gpr.get (reg g)) y) with flags := op.flags x y a.flags} state.mem) :
    env.Computes (.arithmetic (.unary op w (.inPlace (.reg (.low (reg g)))) .set)) a state Q := by
  rintro r _ rfl
  cases w <;> exact ⟨rfl, _, rfl, k⟩

theorem Contract.unary (pc : BitVec 64) (w : Size) (op : Insn.UnaryOp) (g : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.unary op w (.inPlace (.reg (.low (reg g)))) .set)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) :
    let x := (s.registers g).setWidth w.bits
    let y := op.apply x
    let flags := op.flags x y {defaultFlags with cf := s.carryFlag}
    Reaches s {registers := [g]} (· = { s.writeRegister g (written w (s.registers g) y) with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := y == 0#w.bits,
      signFlag := Bits.msb y, carryFlag := flags.cf, overflowFlag := flags.of }) := by
  intro x y flags
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_unary
  dsimp only
  rw [m.regs g real]
  refine ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g _ _ _, ?_, ?_, ?_, ?_,
    by simp [MachineState.writeRegister, Ne.symm real, m.fs], m.xmm, m.files, m.system,by cases op <;> exact m.forward⟩
  all_goals cases op <;> first | rfl | exact m.cf

attribute [rivet] Size32Down.size Insn.Sign.extend Bits.sext Bits.zext

def usesParity : Insn.Cond → Bool
  | .parityEven | .parityOdd => true
  | _ => false

@[rivet] def branchFlags (s : MachineState) : Flags :=
  ⟨s.carryFlag, false, false, s.zeroFlag, s.signFlag, s.overflowFlag, false⟩

theorem Contract.jcc (pc : BitVec 64) (cc : Insn.Cond)
    (supported : usesParity cc = false) (offset : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.jcc cc .b64 offset))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (target : (pc + BitVec.ofNat 64 bs.length + offset).toNat < 2 ^ 47) :
    let next := pc + BitVec.ofNat 64 bs.length
    Reaches s {} (· = if cc.holds (branchFlags s) then {s with status := .running (next + offset)}
      else {s with status := .running next}) := by
  intro next
  refine one location fetched decoded low ?_ ?_
  · split <;> exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  intro X a v m onFault j saved env _ _ restarts
  have eq : cc.holds a.flags = cc.holds (branchFlags s) := by
    cases cc <;> simp [usesParity, Insn.Cond.holds, branchFlags, m.zf, m.cf, m.ov, m.sf] at supported ⊢
  refine .jcc target ?_ ?_
  · intro h
    change cc.holds a.flags = true at h
    rw [eq] at h
    rw [ite_eq_left h]
    exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system,m.forward⟩
  · intro h
    change cc.holds a.flags = false at h
    rw [eq] at h
    rw [ite_eq_right (by simp [h])]
    exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system,m.forward⟩


inductive Displacement
  | relative (d : U64)
  | absolute (d : U64)
  | scaled (i : Rivet.Reg) (scale : Insn.Scale) (d : U64)
  | plain (base : Rivet.Reg) (d : U64)
  | indexed (base i : Rivet.Reg) (scale : Insn.Scale) (d : U64)

def Displacement.address : Displacement → Insn.Address
  | .absolute d => ⟨.ds,.regs none none,d,.b64⟩
  | .relative d => ⟨.ds,.rip,d,.b64⟩
  | .scaled i scale d => ⟨.ds,.regs none (some ⟨reg i,scale⟩),d,.b64⟩
  | .plain base d => ⟨if base == .rbp || base == .rsp then .ss else .ds, .regs (some (reg base)) none, d, .b64⟩
  | .indexed base i scale d => ⟨if base == .rbp || base == .rsp then .ss else .ds, .regs (some (reg base)) (some ⟨reg i,scale⟩), d, .b64⟩

def Displacement.valid : Displacement → Prop
  | .absolute _ | .relative _ => True
  | .plain base _ => base ≠ .fsBase
  | .scaled i _ _ => i ≠ .fsBase
  | .indexed base i _ _ => base ≠ .fsBase ∧ i ≠ .fsBase

instance (d : Displacement) : Decidable d.valid := by cases d <;> unfold Displacement.valid <;> infer_instance

attribute [rivet] Insn.Scale.shift

@[rivet] def Displacement.pointer (s : MachineState) (next : U64) : Displacement → U64
  | .absolute d => d
  | .relative d => next + d
  | .scaled i scale d => s.registers i * (1#64 <<< scale.shift) + d
  | .plain base d => s.registers base + d
  | .indexed base i scale d => s.registers base + s.registers i * (1#64 <<< scale.shift) + d

theorem Displacement.flat (d : Displacement) (r : Regs) :
    Segmentation.longModeBase r d.address.seg = 0#64 := by
  cases d <;> simp only [address] <;> first | rfl | split <;> rfl

theorem Displacement.effective {X s a v d} (m : Matches X s a v)
    (valid : Displacement.valid d) {pc env} (r : Regs) (eq : intRegs r.user = {a.toIntRegs with rip := pc}) :
    Insn.effectiveAddress d.address env r = .ret (d.pointer s pc,r) := by
  have registers : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  cases d with
  | absolute d =>
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rfl
  | relative d =>
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rw [show pc = r.rip from (congrArg IntRegs.rip eq).symm]
    rfl
  | scaled i scale d =>
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rw [← m.regs i valid, ← registers, ← BitVec.twoPow_eq, ← BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  | plain base d =>
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rw [← m.regs base valid, ← registers]
    rfl
  | indexed base i scale d =>
    obtain ⟨rb,ri⟩ := valid
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rw [← m.regs base rb, ← m.regs i ri, ← registers, ← BitVec.twoPow_eq, ← BitVec.shiftLeft_eq_mul_twoPow]
    rfl

theorem readLow {s : MachineState} {X v} (flat : Flat X s v) {p : BitVec 64} {n : Nat}
    (per : permits s.kernel Access.readable p n) (small : 0 < n ∧ n ≤ 16 := by decide) :
    p.toNat + n ≤ 2 ^ 47 := by
  have bound := flat.low p ((permits_iff.mp per).2 p (Nat.le_refl _) (by omega))
  unfold taskSize pageBytes at bound
  omega

theorem writeLow {s : MachineState} {X v} (flat : Flat X s v) {p : BitVec 64}
    (n : Nat) (per : permits s.kernel Access.writable p n) (small : 0 < n ∧ n ≤ 16 := by decide) : p.toNat + n ≤ 2 ^ 47 := by

  have ok := (permits_iff.mp per).2 p (Nat.le_refl _) (by omega)
  have bound := flat.low p (by
    cases e : s.kernel.access p <;> simp [e, Access.writable, Access.readable] at ok ⊢)
  unfold taskSize pageBytes at bound
  omega

theorem storeKept {s : MachineState} {p : BitVec 64}
    (n : Nat) (per : permits s.kernel Access.writable p n) (data : Rivet.Memory) :
    ({s with memory := s.memory.storeBytes p n data} : MachineState).SameExcept s {memory := [Rivet.Internal.Region.written p n]} := by
  have ⟨fits, allowed⟩ := Rivet.Internal.permits_iff.mp per
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro _ q away
    have out := away _ (List.mem_singleton_self _)
    simp only [Region.Contains, Rivet.Internal.Region.written, Rivet.Internal.Region.root_base,
      Rivet.Internal.Region.root_length, Nat.min_eq_left (show n ≤ 2^64 - p.toNat by omega)] at out
    exact ite_eq_right out
  · funext q
    simp only [MachineState.code, Rivet.Memory.storeBytes]
    split
    next exec =>
      have no : ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + n) := by
        rintro ⟨l, u⟩
        have w := allowed q l u
        cases e : s.kernel.access q <;> simp [e, Access.writable, Access.executable] at w exec
      rw [ite_eq_right no]
    next => rfl

theorem writeKept {s : MachineState} {p : BitVec 64}
    (n : Nat) (per : permits s.kernel Access.writable p n) {m} (val : Bits m) :
    ({s with memory := s.memory.storeBytes p n (littleEndianAt val p)} : MachineState).SameExcept s {memory := [Rivet.Internal.Region.written p n]} := by
  exact storeKept n per _

inductive Input
  | reg (g : Rivet.Reg)
  | imm (v : BitVec 64)

def Input.operand (sz : Size) : Input → Insn.RegMemImm sz
  | .reg g => .reg (.low (Rivet.Internal.reg g))
  | .imm v => .imm (v.setWidth sz.bits)

@[rivet] def Input.read (registers : Rivet.Reg → U64) : Input → U64
  | .reg g => registers g
  | .imm v => v

def Input.valid : Input → Prop
  | .reg g => g ≠ .fsBase
  | .imm _ => True

instance (i : Input) : Decidable i.valid := by cases i <;> unfold Input.valid <;> infer_instance

def Input.testOperand (sz : Size) : Input → Insn.RegImm sz
  | .reg g => .reg (.low (Rivet.Internal.reg g))
  | .imm v => .imm (v.setWidth sz.bits)

theorem Input.value {X s a v} (src : Input) (m : Matches X s a v) (real : src.valid) :
    src.read (fun r => a.gpr.get (Rivet.Internal.reg r)) = src.read s.registers := by
  cases src with
  | imm => rfl
  | reg r => exact m.regs r real

theorem computes_store {env : WpEnv} {a : IntRegs} {x : InstrState} {sp : U64} {addr : Insn.Address}
    {source : Input} (plain : Plain x.saved.user) (restarts : env.Restarts x)
    (flat : ∀ r, Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : ∀ r : Regs, intRegs r.user = a → Insn.effectiveAddress addr env.env r = .ret (sp,r))
    (w : Size) (low : sp.toNat + w.bytes ≤ 2 ^ 47)
    {old Q} (apart : env.space.Apart) (held : PointsTo env.space env.footprint x.mem .write sp.toNat old)
    (size : old.length = w.bytes)
    (k : Q a (env.space.store x.mem sp.toNat (Bits.toBytes ((source.read fun r => a.gpr.get (reg r)).setWidth w.bits)))) :
    env.Computes (.move (.mov w (.mem addr (source.testOperand w)))) a x Q := by
  rintro r o rfl
  cases w <;> cases source <;> refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (ptr r rfl) ?_))))))
  all_goals exact .storeSlot plain restarts (by decide) low apart o held size (Names.flat (flat r)) ⟨rfl, _, rfl, k⟩

theorem Contract.store (pc : BitVec 64) (w : Width) (source : Input) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov w.size (.mem d.address (source.testOperand w.size))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (valid : d.valid) (rs : source.valid)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    Reaches s {memory := [Rivet.Internal.Region.written p w.bytes]}
      (· = { s.writeMemory p w ((source.read s.registers).setWidth w.bits) with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept w.bytes writable ((source.read s.registers).setWidth w.bits)
  refine one location fetched decoded low ⟨kept.1, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.bytes (k := .write) writable
  have ok := m.toFlat.write (by cases w <;> decide) writable ((source.read s.registers).setWidth w.bits)
  refine computes_store o.user rst d.flat (Displacement.effective m valid) w.size
    (writeLow m.toFlat w.bytes writable (by cases w <;> decide)) m.apart room (by simp [stream,readSlice]) ?_
  dsimp only
  rw [source.value m rs]
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system,m.forward⟩

inductive Load
  | copy (w : Size)
  | extend (sign : Insn.Sign) (dst : Size16Up) (src : Size32Down)

def Load.instruction (dst : Gpr) (addr : Insn.Address) : Load → Instr
  | .copy w => .move (.mov w (.reg (.low dst) (.mem addr)))
  | .extend sign w src => .move (.extend sign w dst src (.mem addr))

@[rivet] def Load.bytes : Load → Nat
  | .copy w => w.bytes
  | .extend _ _ src => src.size.bytes

theorem Load.small (w : Load) : 0 < w.bytes ∧ w.bytes ≤ 8 := by
  cases w with
  | copy w => cases w <;> decide
  | extend _ _ src => simp only [bytes]; cases src <;> decide

@[rivet] def Load.result (old : U64) : (w : Load) → Bits (8 * w.bytes) → U64
  | .copy w, x => written w old (x.setWidth w.bits)
  | .extend sign w _, x => written w.size old (sign.extend w.bits x)

theorem computes_load {env : WpEnv} {a : IntRegs} {x : InstrState} {sp : U64} {addr : Insn.Address}
    {dst : Gpr} (plain : Plain x.saved.user) (restarts : env.Restarts x)
    (flat : ∀ r, Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : ∀ r : Regs, intRegs r.user = a → Insn.effectiveAddress addr env.env r = .ret (sp,r))
    (w : Load) {v : Bits (8 * w.bytes)} (low : sp.toNat + w.bytes ≤ 2 ^ 47)
    {Q} (held : PointsTo env.space env.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q (a.set dst (w.result (a.gpr.get dst) v)) x.mem) :
    env.Computes (w.instruction dst addr) a x Q := by
  rintro r o rfl
  cases w
  case' copy w => cases w
  case' extend _ w src => cases w <;> cases src
  all_goals refine .bind (.done rfl (.bind (.bind (.bind (.done (ptr r rfl) ?_)))))
  all_goals refine .loadSlot plain restarts (by simp only [Load.bytes]; decide) low o held (Names.flat (flat r)) ?_
  all_goals exact ⟨rfl, _, rfl, k⟩

theorem Contract.load (pc : BitVec 64) (w : Load) (dest : Rivet.Reg) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (w.instruction (reg dest) d.address)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (valid : d.valid) (rd : dest ≠ .fsBase)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    Reaches s {registers := [dest]}
      (· = { s.writeRegister dest (w.result (s.registers dest) (readLittleEndian s.memory p w.bytes)) with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ dest by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .read) readable (Nat.le_trans w.small.2 (by decide))
  refine computes_load o.user rst d.flat (Displacement.effective m valid) w
    (readLow m.toFlat readable ⟨w.small.1,Nat.le_trans w.small.2 (by decide)⟩) room ?_
  dsimp only
  rw [m.regs dest rd]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m dest (w.result (s.registers dest) (readLittleEndian s.memory p w.bytes)) _ _, m.zf, m.cf, m.sf, m.ov, (by simp [MachineState.writeRegister, Ne.symm rd, m.fs]), m.xmm, m.files, m.system,m.forward⟩

def fsLoad (dest : Rivet.Reg) (d : U64) : Instr :=
  .move (.mov .b64 (.reg (.low (reg dest)) (.mem ⟨.fs,.regs none none,d,.b64⟩)))

theorem Contract.loadFS (pc : BitVec 64) (dest : Rivet.Reg) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (fsLoad dest d)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (offset : d.toNat + 8 ≤ 2^47) (rd : dest ≠ .fsBase)
    (readable : permits s.kernel Access.readable (s.registers .fsBase + d) 8) :
    let p := s.registers .fsBase + d
    Reaches s {registers := [dest]}
      (· = { s.writeRegister dest (readLittleEndian s.memory p 8) with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  refine oneVisible location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ dest by simpa using ne]
  intro X a v m f j saved env o _ rst r ord eq
  have fs : r.fs.base = s.registers .fsBase := (congrArg Visible.fsBase eq).trans m.fs
  have naming (_ : Span p 8) : Names r .fs d 8 p := by
    refine ⟨congrArg (· + d) fs, canonicalRange_low offset (by decide), ?_⟩
    change Segmentation.canonicalBase r r.fs.base = true
    unfold Segmentation.canonicalBase
    have bound : r.fs.base.toNat < 2^47 := Nat.lt_of_lt_of_le ord.user.base (Nat.sub_le _ _)
    split
    · exact canonical_low bound
    · rw [canonicalAt, show r.fs.base >>> 47 = 0#64 from BitVec.eq_of_toNat_eq (Nat.shiftRight_eq_zero _ _ bound)]
      rfl
  have address : Insn.effectiveAddress ⟨.fs,.regs none none,d,.b64⟩ env.env r = .ret (d,r) := by
    simp [Insn.effectiveAddress,Insn.AddrOrigin.value,Bits.zext,pure]
    rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done address ?_)))))
  refine .loadSlot (n := 8) o.user rst (by decide) (readLow m.toFlat readable) ord (m.toFlat.word (k := .read) readable) naming ?_
  refine ⟨rfl,(intRegs r.user).set (reg dest) (readLittleEndian s.memory p 8),rfl,?_⟩
  rw [show intRegs r.user = _ from congrArg Visible.toIntRegs eq]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m dest (readLittleEndian s.memory p 8) _ _, m.zf, m.cf, m.sf, m.ov, (by simp [MachineState.writeRegister, Ne.symm rd, m.fs]), m.xmm, m.files, m.system,m.forward⟩

theorem computes_test {env : WpEnv} {a : IntRegs} {state : InstrState}
    {w : Size} {src : Input} {Q : IntRegs → Contents → Prop}
    {arg : Insn.RegMem w} {value : Bits w.bits}
    (read : ∀ r : Regs, Ordinary env.config r → intRegs r.user = a →
      ∀ P : Bits w.bits → Regs → InstrState → Prop, P value r state → env.Runs arg.read r state P)
    (k : let x := value
         let y := (src.read (fun r => a.gpr.get (reg r))).setWidth w.bits
         ∀ f : Flags, f.df = a.flags.df → f.zf = ((x &&& y) == 0#w.bits) → f.sf = BitVec.msb (x &&& y) →
           f.of = false → f.cf = false → Q {a with flags := f} state.mem) :
    env.Computes (.arithmetic (.test w arg (src.testOperand w))) a state Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (read r o rfl _ ?_)))
  cases w <;> cases src <;> refine ⟨trivial, fun free _ => ?_⟩
  all_goals cases free
  all_goals first
    | refine ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩ <;> rfl
    | refine ⟨trivial,fun _ _ => ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩⟩ <;> rfl

inductive Part : Size → Type
  | low {w} (g : Rivet.Reg) : Part w
  | high (g : Insn.HighByte) : Part .b8

namespace Part
variable {w : Size}

@[rivet] def parent : Part w → Rivet.Reg
  | .low g => g
  | .high .ah => .rax
  | .high .bh => .rbx
  | .high .ch => .rcx
  | .high .dh => .rdx

def operand : Part w → Insn.Reg w
  | .low g => .low (reg g)
  | .high g => .high g

@[rivet] def read : Part w → U64 → Bits w.bits
  | .low _, x => x.setWidth w.bits
  | .high _, x => Bits.slice x 8 8

@[rivet] def write : Part w → U64 → Bits w.bits → U64
  | .low _, x, v => written w x v
  | .high _, x, v => Bits.splice x 8 v

theorem reads (g : Part w) (env : Sem.Env) (r : Regs) :
    Insn.readReg g.operand env r = .ret (g.read (r.gpr.get (reg g.parent)),r) := by
  cases g with
  | low => rfl
  | high h => cases h <;> rfl

end Part

theorem Contract.test (pc : BitVec 64) (w : Size) (g : Part w) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.test w (.reg g.operand) (src.testOperand w))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g.parent ≠ .fsBase) (source : src.valid) :
    let z := g.read (s.registers g.parent) &&& (src.read s.registers).setWidth w.bits
    Reaches s {} (· = { s with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := z == 0#w.bits, signFlag := BitVec.msb z,
      carryFlag := false, overflowFlag := false }) := by
  intro z
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m onFault j saved env _ _ restarts
  refine computes_test (value := g.read (s.registers g.parent)) ?_ ?_
  · intro r ord now P k
    rw [← m.regs g.parent real,← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
    exact .done (g.reads _ _) k
  dsimp only
  rw [src.value m source]
  intro f df zf n o c
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,zf,c,n,o,m.fs,m.xmm,m.files,m.system,df.trans m.forward⟩

theorem computes_push {s : WpEnv} {a : IntRegs} {x : InstrState} {sp : U64}
    {src : Insn.RegMemImm .b64} {value : U64} {old Q} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (low : sp.toNat + 8 ≤ 2 ^ 47) (apart : s.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (read : ∀ r : Regs, Ordinary s.config r → intRegs r.user = a →
      ∀ P : U64 → Regs → InstrState → Prop, P value r x → s.Runs src.read r x P)
    (k : Q (a.set .rsp sp) (s.space.store x.mem sp.toNat value.toBytes)) :
    s.Computes (.stack (.push .b64 src)) a x Q := by
  rintro r o rfl
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.done rfl (.bind (read r o rfl _ (.bind (.bind (.done (stackOffset o) ?_))))))
  refine .mono (.storeSlot plain restarts (by decide) low apart o held size (Names.flat rfl) ?_) fun _ _ _ => .bind
  exact .done (moveStack o) ⟨rfl, _, rfl, k⟩

theorem Contract.push (pc : BitVec 64) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.push .b64 (src.operand .b64))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : src.valid)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p .qword (src.read s.registers)).writeRegister .rsp p with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept 8 writable (src.read s.registers)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write (by decide) writable (src.read s.registers)
  have addr : a.gpr.get .rsp = p + 8#64 := (m.regs .rsp (by decide)).trans (by unfold p; bv_omega)
  refine computes_push (value := src.read s.registers) o.user rst (writeLow m.toFlat 8 writable) m.apart addr room rfl ?_ ?_
  · intro r ord now P k
    rw [← src.value m real,← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
    cases src <;> exact .done rfl k
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system,m.forward⟩

theorem Contract.call (pc : BitVec 64) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.call .b64 d)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (target : (pc + BitVec.ofNat 64 bs.length + d).toNat < 2^47)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p .qword (pc + BitVec.ofNat 64 bs.length)).writeRegister .rsp p with
        status := .running (pc + BitVec.ofNat 64 bs.length + d) }) := by
  intro p
  have kept := writeKept 8 writable (pc + BitVec.ofNat 64 bs.length)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write (by decide) writable (pc + BitVec.ofNat 64 bs.length)
  have addr : a.gpr.get .rsp = p + 8#64 := (m.regs .rsp (by decide)).trans (by unfold p; bv_omega)
  refine .call o.user rst (writeLow m.toFlat 8 writable) m.apart addr room rfl target ?_
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system,m.forward⟩


theorem Contract.ret (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.ret .b64 0#16))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (readable : permits s.kernel Access.readable (s.registers .rsp) 8)
    (target : s.returnAddress.toNat < 2^47) :
    Reaches s {registers := [.rsp]} (· = { s.writeRegister .rsp (s.registers .rsp + 8#64) with
      status := .running (readLittleEndian s.memory (s.registers .rsp) 8) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ g ne
    simp [MachineState.writeRegister, show g ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  refine .ret o.user rst (readLow m.toFlat readable) (m.regs .rsp (by decide))
    (m.word (k := .read) readable) target ?_
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m .rsp _ _ _,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

theorem Contract.pop (pc : BitVec 64) (g : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.pop .b64 (.reg (.low (reg g)))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (readable : permits s.kernel Access.readable (s.registers .rsp) 8) :
    Reaches s {registers := [.rsp,g]} (· = { (s.writeRegister .rsp (s.registers .rsp + 8#64)).writeRegister
      g (readLittleEndian s.memory (s.registers .rsp) 8) with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp at ne
    simp [MachineState.writeRegister,ne]
  intro X a v m f j saved env o _ rst
  refine .pop o.user rst (readLow m.toFlat readable) (m.regs .rsp (by decide))
    (m.word (k := .read) readable) ?_
  refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,?_,m.zf,m.cf,m.sf,m.ov,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,m.forward⟩
  intro r ne
  change (((a.gpr.set (reg .rsp) _).set (reg g) _).get (reg r)) = _
  simp only [MachineState.writeRegister,Table.get_set',distinct,m.regs _ ne]

theorem Contract.jump (pc : BitVec 64) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.jmp .b64 d))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (target : (pc + BitVec.ofNat 64 bs.length + d).toNat < 2^47) :
    Reaches s {} (· = {s with status := .running (pc + BitVec.ofNat 64 bs.length + d)}) := by
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst
  refine .jump target ?_
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

end Rivet.Internal
