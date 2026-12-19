module
public import Rivet.Laws.Block
public import Rivet.Machine.Branch
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem computes_test {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Gpr}
    {Q : IntRegs → Contents → Prop}
    (k : ∀ f, f.zf = (a.gpr.get g == 0#64) → f.sf = (a.gpr.get g).msb →
      f.of = false → f.cf = false → Q {a with flags := f} state.mem) :
    env.Computes (User.testSelf g) a state Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := Table.get _ g)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl rfl rfl rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl rfl rfl rfl⟩⟩

theorem Contract.test (pc : BitVec 64) (g : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (User.testSelf (reg g))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    Reaches s {} (· = { s with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := s.registers g == 0#64, signFlag := (s.registers g).msb,
      carryFlag := false, overflowFlag := false }) := by
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m onFault j saved env _ _ restarts
  apply computes_test
  intro f z n o c
  rw [m.regs g real] at z n
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,z,c,n,o,m.fs,m.xmm,m.files,m.system⟩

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

theorem computes_movReg {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {src : Rivet.Reg} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set (reg g) (a.gpr.get (reg src))) state.mem) :
    env.Computes (.move (.mov .b64 (.reg (.low (reg g)) (.reg (.low (reg src)))))) a state Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Contract.movReg (pc : BitVec 64) (g : Rivet.Reg) (src : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov .b64 (.reg (.low (reg g)) (.reg (.low (reg src))))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (read : src ≠ .fsBase) :
    Reaches s {registers := [g]} (· = { s.writeRegister g (s.registers src) with
      status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m onFault j saved env _ _ restarts
  apply computes_movReg
  rw [m.regs src read]
  exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m g (s.registers src) _ _, m.zf, m.cf, m.sf, m.ov,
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


def ss (g : Rivet.Reg) := g == .rbp || g == .rsp

def storeInst (g : Rivet.Reg) (d : U64) (src : Rivet.Reg) :=
  if ss g then stSS (reg g) d (reg src) else st (reg g) d (reg src)

def loadInst (g : Rivet.Reg) (d : U64) (dst : Rivet.Reg) :=
  if ss g then ldSS (reg g) d (reg dst) else ld (reg g) d (reg dst)

theorem readLow {s : MachineState} {X v} (flat : Flat X s v) {p : BitVec 64}
    (per : permits s.kernel Access.readable p 8) : p.toNat < 2 ^ 47 :=
  flat.low p ((Rivet.Internal.permits_iff.mp per).2 p (by omega) (by omega))

theorem writeLow {s : MachineState} {X v} (flat : Flat X s v) {p : BitVec 64}
    (per : permits s.kernel Access.writable p 8) : p.toNat < 2 ^ 47 := by
  have ok := (Rivet.Internal.permits_iff.mp per).2 p (by omega) (by omega)
  apply flat.low
  cases e : s.kernel.access p <;> simp [e, Access.writable, Access.readable] at ok ⊢

theorem writeKept {s : MachineState} {p : BitVec 64}
    (per : permits s.kernel Access.writable p 8) (val : U64) :
    (s.writeMemory p .qword val).SameExcept s {memory := [Rivet.Internal.Region.written p 8]} := by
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

theorem Contract.store (pc : BitVec 64) (base source : Rivet.Reg) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (storeInst base d source)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (rb : base ≠ .fsBase) (rs : source ≠ .fsBase)
    (writable : permits s.kernel Access.writable (s.registers base + d) 8)
    (aligned : (s.registers base + d).toNat % 8 = 0) :
    let p := s.registers base + d
    Reaches s {memory := [Rivet.Internal.Region.written p 8]}
      (· = { s.writeMemory p .qword (s.registers source) with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept writable (s.registers source)
  refine one location fetched decoded low ⟨kept.1, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write writable (s.registers source)
  have addr : a.gpr.get (reg base) + d = p := by rw [m.regs base rb]
  unfold storeInst
  split
  · refine .stSS o.user rst aligned (writeLow m.toFlat writable) addr room rfl ?_
    dsimp only
    rw [m.regs source rs]
    exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩
  · refine .st o.user rst aligned (writeLow m.toFlat writable) addr room rfl ?_
    dsimp only
    rw [m.regs source rs]
    exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, m.regs, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩

theorem Contract.load (pc : BitVec 64) (base dest : Rivet.Reg) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (loadInst base d dest)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (rb : base ≠ .fsBase) (rd : dest ≠ .fsBase)
    (readable : permits s.kernel Access.readable (s.registers base + d) 8)
    (aligned : (s.registers base + d).toNat % 8 = 0) :
    let p := s.registers base + d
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
  have addr : a.gpr.get (reg base) + d = p := by rw [m.regs base rb]
  unfold loadInst
  split
  · refine .ldSS o.user rst aligned (readLow m.toFlat readable) addr room ?_
    exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m dest (readLittleEndian s.memory p 8) _ _, m.zf, m.cf, m.sf, m.ov, (by simp [MachineState.writeRegister, Ne.symm rd, m.fs]), m.xmm, m.files, m.system⟩
  · refine .ld o.user rst aligned (readLow m.toFlat readable) addr room ?_
    exact ⟨⟨m.apart, m.low, m.byte⟩, rfl, setReg m dest (readLittleEndian s.memory p 8) _ _, m.zf, m.cf, m.sf, m.ov, (by simp [MachineState.writeRegister, Ne.symm rd, m.fs]), m.xmm, m.files, m.system⟩

theorem Contract.push (pc : BitVec 64) (src : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.push .b64 (.reg (.low (reg src))))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : src ≠ .fsBase)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8)
    (aligned : (s.registers .rsp - 8#64).toNat % 8 = 0) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p .qword (s.registers src)).writeRegister .rsp p with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept writable (s.registers src)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write writable (s.registers src)
  have addr : a.gpr.get .rsp = p + 8#64 := (m.regs .rsp (by decide)).trans (by unfold p; bv_omega)
  refine .push o.user rst aligned (writeLow m.toFlat writable) addr room rfl ?_
  dsimp only
  rw [m.regs src real]
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩

theorem Contract.call (pc : BitVec 64) (d : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.call .b64 d)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (target : (pc + BitVec.ofNat 64 bs.length + d).toNat < 2^47)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8)
    (aligned : (s.registers .rsp - 8#64).toNat % 8 = 0) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p .qword (pc + BitVec.ofNat 64 bs.length)).writeRegister .rsp p with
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
  refine .call o.user rst aligned (writeLow m.toFlat writable) addr room rfl target ?_
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system⟩


theorem Contract.ret (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.ret .b64 0#16))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (readable : permits s.kernel Access.readable (s.registers .rsp) 8)
    (aligned : (s.registers .rsp).toNat % 8 = 0) (target : s.returnAddress.toNat < 2^47) :
    Reaches s {registers := [.rsp]} (· = { s.writeRegister .rsp (s.registers .rsp + 8#64) with
      status := .running (readLittleEndian s.memory (s.registers .rsp) 8) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ g ne
    simp [MachineState.writeRegister, show g ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  refine .ret o.user rst aligned (readLow m.toFlat readable) (m.regs .rsp (by decide))
    (m.word (k := .read) readable) target ?_
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m .rsp _ _ _,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system⟩

theorem Contract.pop (pc : BitVec 64) (g : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.pop .b64 (.reg (.low (reg g)))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (readable : permits s.kernel Access.readable (s.registers .rsp) 8)
    (aligned : (s.registers .rsp).toNat % 8 = 0) :
    Reaches s {registers := [.rsp,g]} (· = { (s.writeRegister .rsp (s.registers .rsp + 8#64)).writeRegister
      g (readLittleEndian s.memory (s.registers .rsp) 8) with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp at ne
    simp [MachineState.writeRegister,ne]
  intro X a v m f j saved env o _ rst
  refine .pop o.user rst aligned (readLow m.toFlat readable) (m.regs .rsp (by decide))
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
