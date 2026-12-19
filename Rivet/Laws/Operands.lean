module
public import Rivet.Laws.Integer

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem readOperand {env : WpEnv} {x : InstrState} {r : Regs} {sp : U64} {addr : Insn.Address}
    (plain : Plain x.saved.user) (restarts : env.Restarts x) (ord : Ordinary env.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : Insn.effectiveAddress addr env.env r = .ret (sp,r))
    (w : Size) {v : Bits (8*w.bytes)} (low : sp.toNat + w.bytes ≤ 2^47)
    {Q} (held : PointsTo env.space env.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q (v.setWidth w.bits) r x) : env.Runs (Insn.readMem w addr) r x Q := by
  cases w <;> refine .bind (.bind (.done ptr ?_))
  all_goals exact .loadSlot plain restarts (by decide) low ord held (Names.flat flat) k

inductive Comparison
  | left (src : Input)
  | right (g : Rivet.Reg)

def Comparison.instruction (w : Size) (addr : Insn.Address) : Comparison → Instr
  | .left src => .arithmetic (.cmp w (.mem addr (src.testOperand w)))
  | .right g => .arithmetic (.cmp w (.reg (.low (reg g)) (.mem addr)))

@[rivet] def Comparison.argument : Comparison → Input
  | .left src => src
  | .right g => .reg g

@[rivet] def Comparison.first {n} (m r : Bits n) : Comparison → Bits n
  | .left _ => m
  | .right _ => r

theorem computes_compare {env : WpEnv} {a : IntRegs} {state : InstrState} {sp : U64}
    {addr : Insn.Address} {cmp : Comparison}
    (plain : Plain state.saved.user) (restarts : env.Restarts state)
    (flat : ∀ r, Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : ∀ r : Regs, intRegs r.user = a → Insn.effectiveAddress addr env.env r = .ret (sp,r))
    (w : Size) {v : Bits (8*w.bytes)} (low : sp.toNat + w.bytes ≤ 2^47)
    {Q} (held : PointsTo env.space env.footprint state.mem .read sp.toNat v.toBytes)
    (k : let x := v.setWidth w.bits
         let y := (cmp.argument.read (fun r => a.gpr.get (reg r))).setWidth w.bits
         Q {a with flags := Insn.compareFlags (cmp.first x y) (cmp.first y x) a.flags} state.mem) :
    env.Computes (cmp.instruction w addr) a state Q := by
  rintro r o rfl
  cases cmp with
  | left src =>
    refine .bind (.done rfl (.bind (readOperand plain restarts o (flat r) (ptr r rfl) w low held ?_)))
    cases src <;> exact ⟨rfl,_,rfl,k⟩
  | right g =>
    refine .bind (.done rfl (.bind (.done rfl (.bind (readOperand plain restarts o (flat r) (ptr r rfl) w low held ?_)))))
    exact ⟨rfl,_,rfl,k⟩

theorem Contract.compare (pc : U64) (w : Size) (cmp : Comparison) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (cmp.instruction w d.address)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (valid : d.valid) (source : cmp.argument.valid)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let value := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let other := (cmp.argument.read s.registers).setWidth w.bits
    let x := cmp.first value other
    let y := cmp.first other value
    Reaches s {} (· = {s with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := x == y, signFlag := BitVec.msb (x-y), carryFlag := decide (x < y), overflowFlag := x.ssubOverflow y}) := by
  intro p value other x y
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m _ _ saved env o _ rst
  refine computes_compare o.user rst d.flat (Displacement.effective m valid) w
    (readLow m.toFlat readable (by cases w <;> decide)) (m.word (k := .read) readable (by cases w <;> decide)) ?_
  dsimp only
  rw [cmp.argument.value m source]
  refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,?_,subCarry w x y,msb_eq (x-y),subOverflow x y,m.fs,m.xmm,m.files,m.system,m.forward⟩
  change (x - y == 0#w.bits) = (x == y)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [eq_comm, BitVec.eq_sub_iff_add_eq, BitVec.zero_add, eq_comm]

theorem Contract.aluMem (pc : BitVec 64) (w : Size) (op : Insn.AluOp) (g : Part w) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.alu op w (.inPlace (.reg g.operand (.mem d.address))) .set))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g.parent ≠ .fsBase) (valid : d.valid)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let x := g.read (s.registers g.parent)
    let y := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let z := op.apply x y
    Reaches s {registers := [g.parent]} (· = { s.writeRegister g.parent (g.write (s.registers g.parent) z) with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := z == 0#w.bits,
      signFlag := Bits.msb z, carryFlag := (aluFlags op x y z).cf, overflowFlag := (aluFlags op x y z).of }) := by
  intro p x y z
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g.parent by simpa using ne]
  intro X a v m f j saved env o _ rst
  refine computes_alu (value := (readLittleEndian s.memory p w.bytes).setWidth w.bits) ?_ ?_
  · intro r ord now P k
    exact readOperand o.user rst ord (d.flat r) (Displacement.effective m valid r now)
      w (readLow m.toFlat readable (by cases w <;> decide)) (m.word (k := .read) readable (by cases w <;> decide)) k
  dsimp only
  rw [m.regs g.parent real]
  intro fl df zero carry sign overflow
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g.parent (g.write (s.registers g.parent) z) _ _,zero,carry,sign,overflow,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩

theorem Contract.carryMem (pc : BitVec 64) (w : Size) (op : Insn.CarryOp) (g : Part w) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.withCarry op w (.inPlace (.reg g.operand (.mem d.address)))))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g.parent ≠ .fsBase) (valid : d.valid)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let x := g.read (s.registers g.parent)
    let y := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let z := op.apply s.carryFlag x y
    Reaches s {registers := [g.parent]} (· = { s.writeRegister g.parent (g.write (s.registers g.parent) z) with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := z == 0#w.bits,
      signFlag := Bits.msb z, carryFlag := (op.flags x y z defaultFlags).cf, overflowFlag := (op.flags x y z defaultFlags).of }) := by
  intro p x y z
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g.parent by simpa using ne]
  intro X a v m f j saved env o _ rst
  refine computes_carry (value := (readLittleEndian s.memory p w.bytes).setWidth w.bits) ?_ ?_
  · intro r ord now P k
    exact readOperand o.user rst ord (d.flat r) (Displacement.effective m valid r now)
      w (readLow m.toFlat readable (by cases w <;> decide)) (m.word (k := .read) readable (by cases w <;> decide)) k
  dsimp only
  rw [m.regs g.parent real,m.cf]
  intro fl df zero carry sign overflow
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g.parent (g.write (s.registers g.parent) z) _ _,zero,carry,sign,overflow,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩

theorem Contract.testMem (pc : BitVec 64) (w : Size) (d : Displacement) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.test w (.mem d.address) (src.testOperand w))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (source : src.valid) (valid : d.valid)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let z := (readLittleEndian s.memory p w.bytes).setWidth w.bits &&& (src.read s.registers).setWidth w.bits
    Reaches s {} (· = { s with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := z == 0#w.bits, signFlag := z.msb,
      carryFlag := false, overflowFlag := false }) := by
  intro p z
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m onFault j saved env o _ rst
  refine computes_test (value := (readLittleEndian s.memory p w.bytes).setWidth w.bits) ?_ ?_
  · intro r ord now P k
    exact readOperand o.user rst ord (d.flat r) (Displacement.effective m valid r now)
      w (readLow m.toFlat readable (by cases w <;> decide)) (m.word (k := .read) readable (by cases w <;> decide)) k
  dsimp only
  rw [src.value m source]
  intro f df zf n o c
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,zf,c,n,o,m.fs,m.xmm,m.files,m.system,df.trans m.forward⟩

theorem Contract.pushMem (pc : BitVec 64) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.stack (.push .b64 (.mem d.address))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (valid : d.valid)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) 8)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8) :
    let value := readLittleEndian s.memory (d.pointer s (pc + BitVec.ofNat 64 bs.length)) 8
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p .qword value).writeRegister .rsp p with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro value p
  have kept := writeKept 8 writable value
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write (by decide) writable value
  have addr : a.gpr.get .rsp = p + 8#64 := (m.regs .rsp (by decide)).trans (by unfold p; bv_omega)
  refine computes_push (value := value) o.user rst (writeLow m.toFlat 8 writable) m.apart addr room rfl ?_ ?_
  · intro r ord now P k
    exact readOperand o.user rst ord (d.flat r) (Displacement.effective m valid r now) .b64
      (readLow m.toFlat readable) (m.word (k := .read) readable) k
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rsp p _ _, m.zf, m.cf, m.sf, m.ov, m.fs, m.xmm, m.files, m.system,m.forward⟩

theorem Contract.setccMem (pc : U64) (cc : Insn.Cond) (supported : usesParity cc = false)
    (d : Displacement) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.bitOps (.setcc cc (.mem d.address))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (valid : d.valid)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) 1) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let value := Bits.ofBool 8 (cc.holds (branchFlags s))
    Reaches s {memory := [Rivet.Internal.Region.written p 1]}
      (· = {s.writeMemory p .byte value with status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  intro p value
  have kept := writeKept 1 writable value
  refine one location fetched decoded low ⟨kept.1,kept.2,kept.3,kept.4,kept.5,kept.6⟩ ?_
  intro X a v m f j saved env o _ rst r ord now
  have ok := m.toFlat.write (by decide) writable value
  have eq : cc.holds r.flags = cc.holds (branchFlags s) := by
    rw [show r.flags = a.flags from congrArg IntRegs.flags now]
    cases cc <;> simp [usesParity, Insn.Cond.holds, branchFlags, m.zf, m.cf, m.ov, m.sf] at supported ⊢
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (Displacement.effective m valid r now) ?_))))))
  refine .storeSlot o.user rst (by decide) (writeLow m.toFlat 1 writable) m.apart ord
    (m.word (k := .write) writable) (by rw [length_toBytes]) (Names.flat (d.flat r)) ⟨rfl,intRegs r.user,rfl,?_⟩
  rw [eq,now]
  exact ⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

inductive Source
  | reg (g : Rivet.Reg)
  | mem (d : Displacement)

def Source.operand (w : Size) : Source → Insn.RegMem w
  | .reg g => .reg (.low (Rivet.Internal.reg g))
  | .mem d => .mem d.address

@[rivet] def Source.valid (s : MachineState) (next : U64) (w : Size) : Source → Prop
  | .reg g => g ≠ .fsBase
  | .mem d => d.valid ∧ permits s.kernel Access.readable (d.pointer s next) w.bytes

@[rivet] def Source.value (s : MachineState) (next : U64) (w : Size) : Source → Bits w.bits
  | .reg g => (s.registers g).setWidth w.bits
  | .mem d => (readLittleEndian s.memory (d.pointer s next) w.bytes).setWidth w.bits

def Reads (env : WpEnv) (a : IntRegs) (state : InstrState) {w : Size}
    (arg : Insn.RegMem w) (value : Bits w.bits) : Prop :=
  ∀ r : Regs, Ordinary env.config r → intRegs r.user = a →
    ∀ P : Bits w.bits → Regs → InstrState → Prop, P value r state → env.Runs arg.read r state P

theorem Source.read {X s a v next} {i : Source} {w : Size} {env : WpEnv} {saved : Regs}
    (m : Matches X s a v) (valid : i.valid s next w)
    (space : env.space = v.kernel.space) (footprint : env.footprint = X.footprint)
    (plain : Plain saved.user) (rst : env.Restarts ⟨saved,v.mem,false⟩) :
    Reads env {a.toIntRegs with rip := next} ⟨saved,v.mem,false⟩ (i.operand w) (i.value s next w) := by
  intro r o now P k
  cases i with
  | reg g =>
    simp only [value] at k
    rw [← m.regs g valid,← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
    exact .done rfl k
  | mem d =>
    obtain ⟨ok,per⟩ := valid
    refine readOperand plain rst o (d.flat r) (Displacement.effective m ok r now) w
      (readLow m.toFlat per (by cases w <;> decide)) ?_ k
    rw [space,footprint]
    exact m.word (k := .read) per (by cases w <;> decide)

theorem Contract.indirectJump (pc : U64) (t : Insn.Tracking) (i : Source) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.jmpIndirect t .b64 (i.operand .b64)))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (valid : i.valid s (pc + BitVec.ofNat 64 bs.length) .b64)
    (target : (i.value s (pc + BitVec.ofNat 64 bs.length) .b64).toNat < 2^47) :
    Reaches s {} (· = {s with status := .running (i.value s (pc + BitVec.ofNat 64 bs.length) .b64)}) := by
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst r ord now
  refine .bind (.done rfl (.bind (Source.read m valid rfl rfl o.user rst r ord now _ ?_)))
  refine .bind (.jump ord target (.done (tracking (ord.setRip _) t) ?_))
  refine ⟨rfl,{intRegs r.user with rip := i.value s (pc + BitVec.ofNat 64 bs.length) .b64},rfl,?_⟩
  rw [now]
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

theorem Contract.indirectCall (pc : U64) (t : Insn.Tracking) (i : Source) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.branch (.callIndirect t .b64 (i.operand .b64)))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (valid : i.valid s (pc + BitVec.ofNat 64 bs.length) .b64)
    (target : (i.value s (pc + BitVec.ofNat 64 bs.length) .b64).toNat < 2^47)
    (writable : permits s.kernel Access.writable (s.registers .rsp - 8#64) 8) :
    let p := s.registers .rsp - 8#64
    Reaches s {registers := [.rsp], memory := [Rivet.Internal.Region.written p 8]}
      (· = { (s.writeMemory p .qword (pc + BitVec.ofNat 64 bs.length)).writeRegister .rsp p with
        status := .running (i.value s (pc + BitVec.ofNat 64 bs.length) .b64) }) := by
  intro p
  have kept := writeKept 8 writable (pc + BitVec.ofNat 64 bs.length)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp [MachineState.writeRegister, MachineState.writeMemory, show r ≠ .rsp by simpa using ne]
  intro X a v m f j saved env o _ rst r ord now
  have room := m.toFlat.word (k := .write) writable
  have ok := m.toFlat.write (by decide) writable (pc + BitVec.ofNat 64 bs.length)
  have addr : r.gpr.get .rsp = p + 8#64 := by
    rw [show r.gpr = a.gpr from congrArg IntRegs.gpr now,show a.gpr.get .rsp = _ from m.regs .rsp (by decide)]
    unfold p
    bv_omega
  refine .bind (.done rfl (.bind (Source.read m valid rfl rfl o.user rst r ord now _ ?_)))
  refine .bind (.callTo o.user rst (writeLow m.toFlat 8 writable) m.apart ord addr room rfl target ?_)
  let dest := i.value s (pc + BitVec.ofNat 64 bs.length) .b64
  have ordinary : Ordinary env.config {r with rip := dest,gpr := r.gpr.set .rsp p} :=
    ⟨{ord.user with},ord.system,ord.hidden⟩
  refine .done (tracking ordinary t) ⟨rfl,{(intRegs r.user).set .rsp p with rip := dest},rfl,?_⟩
  rw [now,show r.rip = pc + BitVec.ofNat 64 bs.length from congrArg IntRegs.rip now]
  exact ⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,setReg m .rsp p _ _,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

end Rivet.Internal
