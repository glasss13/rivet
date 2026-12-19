module
public import Rivet.Laws.Operands

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem writeReg {pc : U64} {bs : List Byte} {s : MachineState} {i : Instr} {g : Rivet.Reg} {value : U64}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs i) (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase)
    (exec : ∀ {X a v}, Matches X s a v → ∀ (env : WpEnv) (saved r : Regs),
      env.space = v.kernel.space → env.footprint = X.footprint → Plain saved.user →
      env.Restarts ⟨saved,v.mem,false⟩ → Ordinary env.config r →
      intRegs r.user = {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} →
      ∀ Q, Q () {r with gpr := r.gpr.set (reg g) value} ⟨saved,v.mem,false⟩ →
        env.Runs i.dispatch r ⟨saved,v.mem,false⟩ Q) :
    Reaches s {registers := [g]} (· = {s.writeRegister g value with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m _ _ saved env o _ rst r ord now
  refine exec m env saved r rfl rfl o.user rst ord now _ ⟨rfl,(intRegs r.user).set (reg g) value,rfl,?_⟩
  rw [now]
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g value _ _,m.zf,m.cf,m.sf,m.ov,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,m.forward⟩

theorem Contract.mov (pc : U64) (w : Size) (g : Part w) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.mov w (.reg g.operand (src.operand w)))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g.parent ≠ .fsBase) (source : src.valid) :
    Reaches s {registers := [g.parent]} (· = {s.writeRegister g.parent
      (g.write (s.registers g.parent) ((src.read s.registers).setWidth w.bits)) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low real ?_
  intro X a v m env saved r _ _ _ _ _ now Q k
  rw [← m.regs g.parent real, ← src.value m source, ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  cases g <;> (first | cases w | rename_i h; cases h) <;> cases src <;> exact k

theorem Contract.not (pc : U64) (w : Size) (g : Part w) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.not w (.inPlace (.reg g.operand)))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g.parent ≠ .fsBase) :
    Reaches s {registers := [g.parent]} (· = {s.writeRegister g.parent
      (g.write (s.registers g.parent) (~~~(g.read (s.registers g.parent)))) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low real ?_
  intro X a v m env saved r _ _ _ _ _ now Q k
  rw [← m.regs g.parent real, ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  cases g <;> (first | cases w | rename_i h; cases h) <;> exact k

theorem Contract.cwd (pc : U64) (w : Size16Up) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.cwd w))) (low : pc.toNat + bs.length ≤ 2 ^ 47) :
    Reaches s {registers := [.rdx]} (· = {s.writeRegister .rdx
      (written w.size (s.registers .rdx) (Bits.sshiftRight ((s.registers .rax).setWidth w.bits) w.bits)) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low (by decide) ?_
  intro X a v m env saved r _ _ _ _ _ now Q k
  rw [← m.regs .rax (by decide), ← m.regs .rdx (by decide),
      ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  cases w <;> exact k

theorem Contract.setcc (pc : U64) (cc : Insn.Cond) (supported : usesParity cc = false)
    (g : Part .b8) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.bitOps (.setcc cc (.reg g.operand))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g.parent ≠ .fsBase) :
    Reaches s {registers := [g.parent]} (· = {s.writeRegister g.parent
      (g.write (s.registers g.parent) (Bits.ofBool 8 (cc.holds (branchFlags s)))) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low real ?_
  intro X a v m env saved r _ _ _ _ _ now Q k
  have eq : cc.holds a.flags = cc.holds (branchFlags s) := by
    cases cc <;> simp [usesParity, Insn.Cond.holds, branchFlags, m.zf, m.cf, m.ov, m.sf] at supported ⊢
  rw [← eq, ← show r.flags = a.flags from congrArg IntRegs.flags now, ← m.regs g.parent real,
      ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  cases g <;> first | exact k | rename_i h; cases h <;> exact k

theorem Contract.leaReg (pc : U64) (w : Size16Up) (g : Rivet.Reg) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.lea w (reg g) d.address)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (valid : d.valid) :
    Reaches s {registers := [g]} (· = {s.writeRegister g
      (written w.size (s.registers g) ((d.pointer s (pc + BitVec.ofNat 64 bs.length)).setWidth w.bits)) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low real ?_
  intro X a v m env saved r _ _ _ _ _ now Q k
  rw [← m.regs g real, ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  refine .bind (.done rfl (.bind (.done (Displacement.effective m valid r now) ?_)))
  cases w <;> exact k

theorem Contract.cmovcc (pc : U64) (cc : Insn.Cond) (supported : usesParity cc = false)
    (w : Size16Up) (g : Rivet.Reg) (src : Source) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.cmovcc cc w (.inPlace (reg g)) (src.operand w.size))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid s (pc + BitVec.ofNat 64 bs.length) w.size) :
    Reaches s {registers := [g]} (· = {s.writeRegister g (written w.size (s.registers g)
      (if cc.holds (branchFlags s) then src.value s (pc + BitVec.ofNat 64 bs.length) w.size else (s.registers g).setWidth w.bits)) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low real ?_
  intro X a v m env saved r space footprint plain rst ord now Q k
  have read := Source.read m source space footprint plain rst r ord now
  have eq : cc.holds a.flags = cc.holds (branchFlags s) := by
    cases cc <;> simp [usesParity, Insn.Cond.holds, branchFlags, m.zf, m.cf, m.ov, m.sf] at supported ⊢
  rw [← eq, ← show r.flags = a.flags from congrArg IntRegs.flags now, ← m.regs g real,
      ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  dsimp only
  cases h : cc.holds r.flags <;> rw [h] at k
  · refine .bind ?_
    refine ⟨trivial, fun skip _ => ?_⟩
    cases skip
    · refine .bind (.done rfl (.bind (read _ ?_)))
      cases w <;> exact k
    cases w <;> exact k
  refine .bind (.done rfl (.bind (.done rfl (.bind (read _ ?_)))))
  cases w <;> exact k

theorem Contract.extend (pc : U64) (sign : Insn.Sign) (w : Size16Up) (width : Size32Down)
    (g : Rivet.Reg) (src : Part width.size) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.extend sign w (reg g) width (.reg src.operand))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.parent ≠ .fsBase) :
    Reaches s {registers := [g]} (· = {s.writeRegister g (written w.size (s.registers g)
      (sign.extend w.bits (src.read (s.registers src.parent)))) with
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine writeReg location fetched decoded low real ?_
  intro X a v m env saved r _ _ _ _ _ now Q k
  rw [← m.regs g real, ← m.regs src.parent source,
      ← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
  cases w <;> cases width <;> cases src <;> first | exact k | rename_i h; cases h <;> exact k

theorem computes_leave {env : WpEnv} {a : IntRegs} {x : InstrState} {sp value : U64}
    (plain : Plain x.saved.user) (restarts : env.Restarts x) (low : sp.toNat + 8 ≤ 2^47)
    {Q} (bp : a.gpr.get .rbp = sp)
    (held : PointsTo env.space env.footprint x.mem .read sp.toNat value.toBytes)
    (k : Q ((a.set .rsp (sp + 8#64)).set .rbp value) x.mem) :
    env.Computes (.stack (.leave .b64)) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done (moveStack o) ?_)))))
  change r.gpr.get .rbp = sp at bp
  rw [bp]
  dsimp only
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
  let t := {r with gpr := r.gpr.set .rsp sp}
  have ot : Ordinary env.config t := ⟨{o.user with},o.system,o.hidden⟩
  refine .bind (.bind (.done (stackOffset ot) (.bind ?_)))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot (n := 8) plain restarts (by decide) low ot held (Names.flat rfl) ?_) fun _ _ _ => .bind
  refine .bind (.done (moveStack ot) ?_)
  have overwrite : (r.gpr.set .rsp sp).set .rsp (sp + 8#64) = r.gpr.set .rsp (sp + 8#64) := by
    apply Table.ext
    intro j
    by_cases h : j = .rsp <;> simp [Table.get_set,h]
  change env.Runs _ {r with gpr := (r.gpr.set .rsp sp).set .rsp (sp + 8#64)} _ _
  rw [overwrite]
  exact ⟨rfl,_,rfl,k⟩

theorem Contract.leave (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.leave .b64))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (readable : permits s.kernel Access.readable (s.registers .rbp) 8) :
    Reaches s {registers := [.rsp,.rbp]} (· = { (s.writeRegister .rsp (s.registers .rbp + 8#64)).writeRegister
      .rbp (readLittleEndian s.memory (s.registers .rbp) 8) with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp at ne
    simp [MachineState.writeRegister,ne]
  intro X a v m f j saved env o _ rst
  refine computes_leave o.user rst (readLow m.toFlat readable) (m.regs .rbp (by decide))
    (m.word (k := .read) readable) ?_
  refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,?_,m.zf,m.cf,m.sf,m.ov,
    m.fs,m.xmm,m.files,m.system,m.forward⟩
  intro r ne
  change (((a.gpr.set (reg .rsp) _).set (reg .rbp) _).get (reg r)) = _
  simp only [MachineState.writeRegister,Table.get_set',distinct,m.regs _ ne]

end Rivet.Internal
