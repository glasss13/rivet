module
public import Rivet.Laws.Block
public import Rivet.Machine.Branch
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [rivet] Condition.holds ExecutionStatus.running.injEq ExecutionStatus.exited.injEq

theorem distinct {r g : Rivet.Reg} : reg r = reg g ↔ r = g := by
  cases r <;> cases g <;> decide

theorem setReg {s : MachineState} {a : Visible} {v X} (m : Matches X s a v)
    (g : Rivet.Reg) (val : U64) (f : Flags) (pc : U64) :
    ∀ r, r ≠ Rivet.Reg.fsBase →
      (IntRegs.mk (a.gpr.set (reg g) val) pc f).gpr.get (reg r) =
      (s.writeRegister g val).registers r := by
  intro r ne
  simp only [MachineState.writeRegister, Table.get_set', distinct, m.regs _ ne]

def unary (op : Insn.UnaryOp) (g : Rivet.Reg) : Instr :=
  .arithmetic (.unary op .b64 (.inPlace (.reg (.low (reg g)))) .set)

def defaultFlags : Flags := .ofBits 0#64

theorem computes_inc {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {Q : IntRegs → Contents → Prop}
    (k : let x := a.gpr.get (reg g)
         let y := x + 1#64
         Q {a.set (reg g) y with flags := Insn.UnaryOp.flags x y a.flags .inc } state.mem) :
    env.Computes (unary .inc g) a state Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Contract.inc (pc : BitVec 64) (g : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (unary .inc g)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    let x := s.registers g
    let y := x + 1#64
    Reaches s {registers := [g]} (· = { s.writeRegister g y with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := y == 0#64,
      signFlag := Bits.msb y, carryFlag := s.carryFlag,
      overflowFlag := (X86.Insn.addFlags x 1#64 y defaultFlags).of }) := by
  intro x y
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_inc
  dsimp only
  rw [m.regs g real]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g y _ _, rfl, m.cf, rfl, rfl, (by simp [MachineState.writeRegister, Ne.symm real, m.fs]), m.xmm, m.files, m.system⟩


theorem computes_dec {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {Q : IntRegs → Contents → Prop}
    (k : let x := a.gpr.get (reg g)
         let y := x - 1#64
         Q {a.set (reg g) y with flags := Insn.UnaryOp.flags x y a.flags .dec } state.mem) :
    env.Computes (unary .dec g) a state Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Contract.dec (pc : BitVec 64) (g : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (unary .dec g)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    let x := s.registers g
    let y := x - 1#64
    Reaches s {registers := [g]} (· = { s.writeRegister g y with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := y == 0#64,
      signFlag := Bits.msb y, carryFlag := s.carryFlag,
      overflowFlag := (X86.Insn.subFlags x 1#64 y defaultFlags).of }) := by
  intro x y
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_dec
  dsimp only
  rw [m.regs g real]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g y _ _, rfl, m.cf, rfl, rfl, (by simp [MachineState.writeRegister, Ne.symm real, m.fs]), m.xmm, m.files, m.system⟩


theorem computes_movImm {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {n : U64} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set (reg g) n) state.mem) :
    env.Computes (.move (.mov .b64 (.reg (.low (reg g)) (.imm n)))) a state Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Contract.movImm (pc : BitVec 64) (g : Rivet.Reg) (n : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov .b64 (.reg (.low (reg g)) (.imm n))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    Reaches s {registers := [g]} (· = { s.writeRegister g n with
      status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_movImm
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g n _ _, m.zf, m.cf, m.sf, m.ov,
    by simp [MachineState.writeRegister, Ne.symm real, m.fs], m.xmm, m.files, m.system⟩

theorem computes_mov32 {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {n : BitVec 32} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set (reg g) (n.setWidth 64)) state.mem) :
    env.Computes (.move (.mov .b32 (.reg (.low (reg g)) (.imm n)))) a state Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Contract.mov32 (pc : BitVec 64) (g : Rivet.Reg) (n : BitVec 32) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov .b32 (.reg (.low (reg g)) (.imm n))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    Reaches s {registers := [g]} (· = { s.writeRegister g (n.setWidth 64) with
      status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_mov32
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g (n.setWidth 64) _ _, m.zf, m.cf, m.sf, m.ov,
    by simp [MachineState.writeRegister, Ne.symm real, m.fs], m.xmm, m.files, m.system⟩

inductive RegisterMove
  | copy (width : Size32Up)
  | extend (sign : Insn.Sign) (dst : Size32Up) (src : Size32Down)

def movRegs (move : RegisterMove) (g src : Rivet.Reg) : Instr :=
  match move with
  | .copy w => .move (.mov w.size (.reg (.low (reg g)) (.reg (.low (reg src)))))
  | .extend sign dst width => .move (.extend sign dst.embed (reg g) width (.reg (.low (reg src))))

@[rivet] def movValue (move : RegisterMove) (v : U64) : U64 :=
  match move with
  | .copy w => (v.setWidth w.bits).setWidth 64
  | .extend sign dst width => (sign.extend dst.bits (v.setWidth width.size.bits)).setWidth 64

attribute [rivet] Size32Down.size Insn.Sign.extend Bits.sext Bits.zext

theorem computes_movReg {move : RegisterMove} {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {src : Rivet.Reg} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set (reg g) (movValue move (a.gpr.get (reg src)))) state.mem) :
    env.Computes (movRegs move g src) a state Q := by
  rintro r _ rfl
  cases move with
  | copy w => cases w <;> exact ⟨rfl, _, rfl, k⟩
  | extend sign dst width => cases dst <;> cases width <;> exact ⟨rfl,_,rfl,k⟩

theorem Contract.movReg (pc : BitVec 64) (move : RegisterMove) (g : Rivet.Reg) (src : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (movRegs move g src)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (read : src ≠ .fsBase) :
    Reaches s {registers := [g]} (· = { s.writeRegister g (movValue move (s.registers src)) with
      status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_movReg
  rw [m.regs src read]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g (movValue move (s.registers src)) _ _, m.zf, m.cf, m.sf, m.ov,
    by simp [MachineState.writeRegister, Ne.symm real, m.fs], m.xmm, m.files, m.system⟩

def cond : Condition → Insn.Cond
  | .equal => .equal
  | .notEqual => .notEqual
  | .below => .below
  | .aboveOrEqual => .aboveOrEqual
  | .belowOrEqual => .belowOrEqual
  | .above => .above
  | .sign => .negative
  | .notSign => .nonNegative
  | .less => .less
  | .greaterOrEqual => .greaterOrEqual
  | .lessOrEqual => .lessOrEqual
  | .greater => .greater
  | .overflow => .overflow
  | .notOverflow => .noOverflow

theorem Contract.jcc (pc : BitVec 64) (cc : Condition) (offset : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.jcc (cond cc) .b64 offset))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (target : (pc + BitVec.ofNat 64 bs.length + offset).toNat < 2 ^ 47) :
    let next := pc + BitVec.ofNat 64 bs.length
    Reaches s {} (· = if cc.holds s then {s with status := .running (next + offset)}
      else {s with status := .running next}) := by
  intro next
  refine one location fetched decoded low ?_ ?_
  · split <;> exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  intro X a v m onFault j saved env _ _ restarts
  have eq : (cond cc).holds a.flags = cc.holds s := by
    cases cc <;> simp [cond, Insn.Cond.holds, Condition.holds, m.zf,m.cf,m.ov,m.sf,
      Bool.or_comm, Bool.and_comm, Bool.not_or]
  refine .jcc target ?_ ?_
  · intro h
    change (cond cc).holds a.flags = true at h
    rw [eq] at h
    rw [ite_eq_left h]
    exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩
  · intro h
    change (cond cc).holds a.flags = false at h
    rw [eq] at h
    rw [ite_eq_right (by simp [h])]
    exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩


inductive Displacement
  | plain (d : U64)
  | indexed (i : Rivet.Reg) (scale : Insn.Scale) (d : U64)

def Displacement.address (base : Rivet.Reg) (disp : Displacement) : Insn.Address :=
  let seg : Seg := if base == .rbp || base == .rsp then .ss else .ds
  match disp with
  | .plain d => ⟨seg, .regs (some (reg base)) none, d, .b64⟩
  | .indexed i scale d => ⟨seg, .regs (some (reg base)) (some ⟨reg i,scale⟩), d, .b64⟩

def Displacement.valid : Displacement → Prop
  | .plain _ => True
  | .indexed i _ _ => i ≠ .fsBase

instance (d : Displacement) : Decidable d.valid := by cases d <;> unfold Displacement.valid <;> infer_instance

@[rivet] def factor : Insn.Scale → U64
  | .x1 => 1#64
  | .x2 => 2#64
  | .x4 => 4#64
  | .x8 => 8#64

@[rivet] def Displacement.pointer (s : MachineState) (base : Rivet.Reg) : Displacement → U64
  | .plain d => s.registers base + d
  | .indexed i scale d => s.registers base + s.registers i * factor scale + d

theorem Displacement.flat (d : Displacement) (base : Rivet.Reg) (r : Regs) :
    Segmentation.longModeBase r (d.address base).seg = 0#64 := by
  cases d <;> simp only [address] <;> split <;> rfl

theorem Displacement.effective {X s a v base d} (m : Matches X s a v) (rb : base ≠ Rivet.Reg.fsBase)
    (valid : Displacement.valid d) {pc env} (r : Regs) (eq : intRegs r.user = {a.toIntRegs with rip := pc}) :
    Insn.effectiveAddress (d.address base) env r = .ret (d.pointer s base,r) := by
  have registers : r.gpr = a.gpr := congrArg IntRegs.gpr eq
  cases d with
  | plain d =>
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rw [← m.regs base rb, ← registers]
    rfl
  | indexed i scale d =>
    simp [Insn.effectiveAddress, address, Insn.AddrOrigin.value, Bits.zext, pure, pointer]
    rw [← m.regs base rb, ← m.regs i valid, ← registers, ← show BitVec.twoPow 64 scale.shift = factor scale by cases scale <;> rfl, ← BitVec.shiftLeft_eq_mul_twoPow]
    rfl

theorem readLow {s : MachineState} {X v} (flat : Flat X s v) {p : BitVec 64}
    (per : permits s.kernel Access.readable p 8) : p.toNat + 8 ≤ 2 ^ 47 := by
  obtain ⟨fits,allowed⟩ := Rivet.Internal.permits_iff.mp per
  have last : (p + 7#64).toNat = p.toNat + 7 := by bv_omega
  have bound := flat.low _ (allowed (p+7#64) (by omega) (by omega))
  omega

theorem writeLow {s : MachineState} {X v} (flat : Flat X s v) {p : BitVec 64}
    (per : permits s.kernel Access.writable p 8) : p.toNat + 8 ≤ 2 ^ 47 := by
  obtain ⟨fits,allowed⟩ := Rivet.Internal.permits_iff.mp per
  apply readLow flat
  refine Rivet.Internal.permits_iff.mpr ⟨fits,fun q l u => ?_⟩
  have ok := allowed q l u
  cases e : s.kernel.access q <;> simp [e, Access.writable, Access.readable] at ok ⊢

theorem writeKept {s : MachineState} {p : BitVec 64}
    (per : permits s.kernel Access.writable p 8) (val : U64) :
    (s.writeMemory p val).SameExcept s {memory := [Rivet.Internal.Region.written p 8]} := by
  obtain ⟨fits, allowed⟩ := Rivet.Internal.permits_iff.mp per
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro _ q away
    have out := away _ (List.mem_singleton_self _)
    simp only [Region.Contains, Rivet.Internal.Region.written, Rivet.Internal.Region.root_base,
      Rivet.Internal.Region.root_length, Nat.min_eq_left (show 8 ≤ 2^64 - p.toNat by omega)] at out
    exact ite_eq_right out
  · funext q
    simp only [MachineState.code, MachineState.writeMemory, Rivet.Memory.storeBytes]
    split
    next exec =>
      have no : ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 8) := by
        rintro ⟨l, u⟩
        have w := allowed q l u
        cases e : s.kernel.access q <;> simp [e, Access.writable, Access.executable] at w exec
      rw [ite_eq_right no]; simp [exec]
    next ne => simp [ne]

theorem Contract.store (pc : BitVec 64) (base source : Rivet.Reg) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov .b64 (.mem (d.address base) (.reg (.low (reg source))))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (rb : base ≠ .fsBase) (valid : d.valid) (rs : source ≠ .fsBase)
    (writable : permits s.kernel Access.writable (d.pointer s base) 8) :
    let p := d.pointer s base
    Reaches s {memory := [Rivet.Internal.Region.written p 8]}
      (· = { s.writeMemory p (s.registers source) with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept writable (s.registers source)
  refine one location fetched decoded low ⟨kept.1, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write writable (s.registers source)
  refine .st o.user rst (writeLow m.toFlat writable) (d.flat base) (Displacement.effective m rb valid) m.apart room rfl ?_
  dsimp only
  rw [m.regs source rs]
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩

theorem Contract.load (pc : BitVec 64) (base dest : Rivet.Reg) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov .b64 (.reg (.low (reg dest)) (.mem (d.address base)))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (rb : base ≠ .fsBase) (valid : d.valid) (rd : dest ≠ .fsBase)
    (readable : permits s.kernel Access.readable (d.pointer s base) 8) :
    let p := d.pointer s base
    Reaches s {registers := [dest]}
      (· = { s.writeRegister dest (readLittleEndian s.memory p 8) with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ dest by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .read) readable
  refine .ld o.user rst (readLow m.toFlat readable) (d.flat base) (Displacement.effective m rb valid) room ?_
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m dest (readLittleEndian s.memory p 8) _ _, m.zf, m.cf, m.sf, m.ov, (by simp [MachineState.writeRegister, Ne.symm rd, m.fs]), m.xmm, m.files, m.system⟩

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
  refine .loadSlot o.user rst (readLow m.toFlat readable) ord (m.toFlat.word (k := .read) readable) naming ?_
  refine ⟨rfl,(intRegs r.user).set (reg dest) (readLittleEndian s.memory p 8),rfl,?_⟩
  rw [show intRegs r.user = _ from congrArg Visible.toIntRegs eq]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m dest (readLittleEndian s.memory p 8) _ _, m.zf, m.cf, m.sf, m.ov, (by simp [MachineState.writeRegister, Ne.symm rd, m.fs]), m.xmm, m.files, m.system⟩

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

theorem computes_test {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {w : Size} {src : Input} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let y := (src.read (fun r => a.gpr.get (reg r))).setWidth w.bits
         ∀ f : Flags, f.zf = ((x &&& y) == 0#w.bits) → f.sf = (x &&& y).msb →
           f.of = false → f.cf = false → Q {a with flags := f} state.mem) :
    env.Computes (.arithmetic (.test w (.reg (.low (reg g))) (src.testOperand w))) a state Q := by
  rintro r _ rfl
  cases w <;> cases src <;> refine ⟨trivial, fun free _ => ?_⟩
  all_goals cases free
  all_goals first
    | exact ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩
    | exact ⟨trivial,fun _ _ => ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩⟩

theorem Contract.test (pc : BitVec 64) (w : Size) (g : Rivet.Reg) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.test w (.reg (.low (reg g))) (src.testOperand w))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid) :
    let z := (s.registers g).setWidth w.bits &&& (src.read s.registers).setWidth w.bits
    Reaches s {} (· = { s with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := z == 0#w.bits, signFlag := z.msb,
      carryFlag := false, overflowFlag := false }) := by
  intro z
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m onFault j saved env _ _ restarts
  apply computes_test
  dsimp only
  rw [src.value m source,m.regs g real]
  intro f zf n o c
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,zf,c,n,o,m.fs,m.xmm,m.files,m.system⟩

theorem computes_push {s : WpEnv} {a : IntRegs} {x : InstrState} {sp : U64}
    {src : Input} {old Q} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (low : sp.toNat + 8 ≤ 2 ^ 47) (apart : s.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q (a.set .rsp sp) (s.space.store x.mem sp.toNat (src.read (fun g => a.gpr.get (reg g))).toBytes)) :
    s.Computes (.stack (.push .b64 (src.operand .b64))) a x Q := by
  rintro r o rfl
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  cases src <;> refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (stackOffset o) ?_))))))
  all_goals refine .mono (.storeSlot plain restarts low apart o held size (Names.flat rfl) ?_) fun _ _ _ => .bind
  all_goals exact .done (moveStack o) ⟨rfl, _, rfl, k⟩

theorem Contract.push (pc : BitVec 64) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.push .b64 (src.operand .b64))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : src.valid)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p (src.read s.registers)).writeRegister .rsp p with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept writable (src.read s.registers)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write writable (src.read s.registers)
  have addr : a.gpr.get .rsp = p + 8#64 := (m.regs .rsp (by decide)).trans (by unfold p; bv_omega)
  refine computes_push o.user rst (writeLow m.toFlat writable) m.apart addr room rfl ?_
  dsimp only
  rw [src.value m real]
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩

theorem Contract.call (pc : BitVec 64) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.call .b64 d)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (target : (pc + BitVec.ofNat 64 bs.length + d).toNat < 2^47)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p (pc + BitVec.ofNat 64 bs.length)).writeRegister .rsp p with
        status := .running (pc + BitVec.ofNat 64 bs.length + d) }) := by
  intro p
  have kept := writeKept writable (pc + BitVec.ofNat 64 bs.length)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write writable (pc + BitVec.ofNat 64 bs.length)
  have addr : a.gpr.get .rsp = p + 8#64 := (m.regs .rsp (by decide)).trans (by unfold p; bv_omega)
  refine .call o.user rst (writeLow m.toFlat writable) m.apart addr room rfl target ?_
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩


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
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m .rsp _ _ _,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system⟩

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
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system⟩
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
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system⟩

end Rivet.Internal
