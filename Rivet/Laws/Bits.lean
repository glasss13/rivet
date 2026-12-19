module
public import Rivet.Laws.Register

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

@[rivet] def bitIndex (w : Size16Up) (regs : Rivet.Reg → U64) : Input → U64
  | .imm v => BitVec.ofNat 64 ((v.setWidth w.bits).toNat % w.bits)
  | .reg g => ((regs g).setWidth w.bits).signExtend 64

theorem computes_bt {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {w : Size16Up} {idx : Input} {Q : IntRegs → Contents → Prop}
    (k : let offset := bitIndex w (fun r => a.gpr.get (reg r)) idx
         ∀ f : Flags, f.df = a.flags.df → f.cf = ((a.gpr.get (reg g)).setWidth w.bits).getLsbD (offset.toNat % w.bits) →
           Q {a with flags := f} state.mem) :
    env.Computes (.bitOps (.bt w (.reg (.low (reg g))) (idx.testOperand w.size))) a state Q := by
  rintro r _ rfl
  cases w <;> cases idx <;> refine ⟨trivial, fun free _ => ?_⟩ <;> cases free
  all_goals try refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩
  all_goals refine ⟨trivial,fun free _ => ?_⟩ <;> cases free
  all_goals try refine ⟨trivial,fun _ _ => ?_⟩
  all_goals refine ⟨rfl,_,rfl,k _ ?_ ?_⟩ <;> rfl

theorem Contract.bt (pc : U64) (w : Size16Up) (g : Rivet.Reg) (idx : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.bitOps (.bt w (.reg (.low (reg g))) (idx.testOperand w.size))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : idx.valid) :
    let offset := bitIndex w s.registers idx
    Reaches s {} (fun t => ∃ sign overflow zero, t = {s with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := zero, signFlag := sign,
      carryFlag := ((s.registers g).setWidth w.bits).getLsbD (offset.toNat % w.bits), overflowFlag := overflow }) := by
  intro offset
  refine oneOf location fetched decoded low ?_
  intro X a v m _ _ saved env _ _ _ r ord now
  suffices env.Computes (.bitOps (.bt w (.reg (.low (reg g))) (idx.testOperand w.size)))
      {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} ⟨saved,v.mem,false⟩
      (fun b u => Running X s {} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  apply computes_bt
  have off : bitIndex w (fun r => a.gpr.get (reg r)) idx = offset := by
    cases idx with
    | imm => rfl
    | reg i => simp only [offset,bitIndex,m.regs i source]
  dsimp only
  rw [off,m.regs g real]
  intro f df cf
  refine ⟨_,?_,?_,f.sf,f.of,f.zf,rfl⟩
  · exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,rfl,cf,rfl,rfl,m.fs,m.xmm,m.files,m.system,df.trans m.forward⟩
  exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

theorem scanFlags {env : WpEnv} {r : Regs} {state : InstrState} {n : Nat} {x : Bits n} {u : ChipResult}
    {Q : Unit → Regs → InstrState → Prop}
    (k : ∀ f : Flags, f.df = r.flags.df → f.zf = (x.toNat == 0) → Q () {r with flags := f} state) :
    env.Runs (Insn.setScanFlags u x) r state Q := by
  refine .bind (.done rfl (.bind (.done (show Sem.quirk .scanFreesFlags _ _ =
    .ret (env.env.cpu.hasQuirk .scanFreesFlags, _) from rfl) ?_)))
  cases env.env.cpu.hasQuirk .scanFreesFlags
  · refine ⟨trivial,fun keep _ => ?_⟩
    cases keep
    · refine ⟨trivial, fun free _ => ?_⟩
      cases free
      · exact k _ rfl rfl
      exact ⟨trivial,fun _ _ => k _ rfl rfl⟩
    exact k _ rfl rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact k _ rfl rfl
  exact ⟨trivial,fun _ _ => ⟨trivial,fun _ _ => ⟨trivial,fun _ _ =>
    ⟨trivial,fun _ _ => ⟨trivial,fun _ _ => k _ rfl rfl⟩⟩⟩⟩⟩

attribute [rivet] Insn.Half.firstSet

@[rivet] def scanValue (w : Size16Up) (start : Insn.Half) (old : U64) (x : Bits w.bits) (clear : Bool) : U64 :=
  if x.toNat == 0 then
    if clear then written w.size old (old.setWidth w.bits) else old
  else written w.size old (BitVec.ofNat w.bits (start.firstSet x))

theorem conditionalWrite {env : WpEnv} {r : Regs} {s : InstrState} {Q} {m : Sem Unit} {d : Choice}
    (kept : Q () r s) (changed : env.Runs m r s Q) : env.Runs (Sem.whenShown d m) r s Q := by
  refine ⟨trivial, fun b _ => ?_⟩
  cases b
  · exact kept
  exact changed

theorem computes_scan {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg} {src : Source}
    {w : Size16Up} {start : Insn.Half} {Q : IntRegs → Contents → Prop}
    {value : Bits w.bits} (read : Reads env a state (src.operand w.size) value)
    (k : let x := value
         ∀ (clear : Bool) (f : Flags), f.df = a.flags.df → f.zf = (x.toNat == 0) →
           Q {a.set (reg g) (scanValue w start (a.gpr.get (reg g)) x clear) with flags := f} state.mem) :
    env.Computes (.bitOps (.scan start w (reg g) (src.operand w.size))) a state Q := by
  rintro r ord rfl
  let x := value
  have same : r.gpr.set (reg g) (r.gpr.get (reg g)) = r.gpr := by
    apply Table.ext
    intro i
    simp [Table.get_set]
    intro h; rw [h]
  have branch : ∀ (b : Bool), (x.toNat == 0) = b →
      ∀ f : Flags, f.df = r.flags.df → f.zf = (x.toNat == 0) → ∀ clear : Bool,
      Q { (intRegs r.user).set (reg g) (if b then
        if clear then written w.size (r.gpr.get (reg g)) ((r.gpr.get (reg g)).setWidth w.bits) else r.gpr.get (reg g)
        else written w.size (r.gpr.get (reg g)) (BitVec.ofNat w.bits (start.firstSet x))) with flags := f} state.mem := by
    intro b h f df z clear
    subst b
    exact k clear f df z
  cases w <;> refine .bind (.done rfl (.bind (read r ord rfl _ (.bind (.bind (.done rfl ?_))))))
  all_goals split
  all_goals first
    | refine .done rfl (scanFlags ?_)
    | refine conditionalWrite (scanFlags ?_) (.done rfl (scanFlags ?_))
  all_goals intro f df z
  all_goals first
    | refine ⟨rfl,_,rfl,branch false (Bool.eq_false_iff.mpr (by assumption)) f df z false⟩
    | refine ⟨rfl,_,rfl,branch true ?_ f df z true⟩; assumption
    | have h := branch true (by assumption) f df z false
      simp only [Bool.false_eq_true, ↓reduceIte,IntRegs.set,intRegs,same] at h
      exact ⟨rfl,_,rfl,h⟩

theorem Contract.scan (pc : U64) (start : Insn.Half) (w : Size16Up) (g : Rivet.Reg) (src : Source) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.bitOps (.scan start w (reg g) (src.operand w.size))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid s (pc + BitVec.ofNat 64 bs.length) w.size) :
    let x := src.value s (pc + BitVec.ofNat 64 bs.length) w.size
    Reaches s {registers := [g]} (fun t => ∃ carry sign overflow clear, t =
      {s.writeRegister g (scanValue w start (s.registers g) x clear) with
        status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := x.toNat == 0, signFlag := sign,
        carryFlag := carry, overflowFlag := overflow}) := by
  intro x
  refine oneOf location fetched decoded low ?_
  intro X a v m _ _ saved env o _ rst r ord now
  suffices env.Computes (.bitOps (.scan start w (reg g) (src.operand w.size)))
      {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} ⟨saved,v.mem,false⟩
      (fun b u => Running X s {registers := [g]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  refine computes_scan (Source.read m source rfl rfl o.user rst) ?_
  dsimp only
  rw [m.regs g real]
  intro clear f df zf
  refine ⟨_,?_,?_,f.cf,f.sf,f.of,clear,rfl⟩
  · exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g _ _ _,zf,rfl,rfl,rfl,
      by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ r ne
  simp [MachineState.writeRegister, show r ≠ g by simpa using ne]

theorem trailing (x : Bits n) : Insn.trailingZeros x = x.ctz.toNat := by
  have bound : n < 2 ^ n := Nat.lt_two_pow_self
  by_cases h : x = 0#n
  · subst x
    have empty : Bits.onePositions (0#n) = [] := List.filter_eq_nil_iff.mpr (by simp [Bits.bit])
    simp [Insn.trailingZeros,empty,Nat.mod_eq_of_lt bound]
  have inside : x.ctz.toNat < n := by
    have lt := BitVec.ctz_lt_iff_ne_zero.mpr h
    simpa [BitVec.lt_def,Nat.mod_eq_of_lt bound] using lt
  have hit : x.ctz.toNat ∈ Bits.onePositions x :=
    List.mem_filter.mpr ⟨List.mem_range.mpr inside,BitVec.getLsbD_true_ctz_of_ne_zero h⟩
  have ordered : (Bits.onePositions x).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  unfold Insn.trailingZeros
  cases eq : Bits.onePositions x with
  | nil => rw [eq] at hit; contradiction
  | cons i l =>
    have first : x.getLsbD i = true := (List.mem_filter.mp
      (show i ∈ Bits.onePositions x by simp [eq])).2
    rw [eq] at ordered hit
    rcases List.mem_cons.mp hit with e|e
    · exact e.symm
    have lt := (List.pairwise_cons.mp ordered).1 _ e
    exact nomatch first.symm.trans (BitVec.getLsbD_false_of_lt_ctz lt)

theorem computes_tzcnt {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg} {src : Source}
    {w : Size16Up} {Q : IntRegs → Contents → Prop}
    {value : Bits w.bits} (read : Reads env a state (src.operand w.size) value)
    (k : let x := value
         ∀ f : Flags, f.df = a.flags.df → f.cf = (x == 0#w.bits) → f.zf = (x.ctz == 0#w.bits) →
           Q {a.set (reg g) (written w.size (a.gpr.get (reg g)) x.ctz) with flags := f} state.mem) :
    env.Computes (.bitOps (.countZeros .low w (reg g) (src.operand w.size) .set)) a state Q := by
  rintro r ord rfl
  let x := value
  have next (f : Flags) (df : f.df = r.flags.df) (cf : f.cf = (x.toNat == 0))
      (zf : f.zf = (Insn.trailingZeros x == 0)) :
      Q { (intRegs r.user).set (reg g) (written w.size (r.gpr.get (reg g)) (BitVec.ofNat w.bits (Insn.trailingZeros x)))
        with flags := f } state.mem := by
    rw [trailing,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [trailing] at zf
    refine k f df (cf.trans ?_) (zf.trans ?_) <;> apply Bool.eq_iff_iff.mpr <;> simp [← BitVec.toNat_inj,x]
  cases w <;> refine .bind (.done rfl (.bind (read r ord rfl _ ⟨trivial,fun free _ => ?_⟩))) <;> cases free
  all_goals try refine ⟨trivial,fun _ _ => ⟨trivial,fun _ _ => ⟨trivial,fun _ _ => ⟨trivial,fun _ _ => ?_⟩⟩⟩⟩
  all_goals refine ⟨rfl,_,rfl,next _ ?_ ?_ ?_⟩ <;> rfl

theorem Contract.tzcnt (pc : U64) (w : Size16Up) (g : Rivet.Reg) (src : Source) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.bitOps (.countZeros .low w (reg g) (src.operand w.size) .set)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid s (pc + BitVec.ofNat 64 bs.length) w.size) :
    let x := src.value s (pc + BitVec.ofNat 64 bs.length) w.size
    Reaches s {registers := [g]} (fun t => ∃ sign overflow, t =
      {s.writeRegister g (written w.size (s.registers g) x.ctz) with
        status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := x.ctz == 0#w.bits, signFlag := sign,
        carryFlag := x == 0#w.bits, overflowFlag := overflow}) := by
  intro x
  refine oneOf location fetched decoded low ?_
  intro X a v m _ _ saved env o _ rst r ord now
  suffices env.Computes (.bitOps (.countZeros .low w (reg g) (src.operand w.size) .set))
      {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} ⟨saved,v.mem,false⟩
      (fun b u => Running X s {registers := [g]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  refine computes_tzcnt (Source.read m source rfl rfl o.user rst) ?_
  dsimp only
  rw [m.regs g real]
  intro f df cf zf
  refine ⟨_,?_,?_,f.sf,f.of,rfl⟩
  · exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g _ _ _,zf,cf,rfl,rfl,
      by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ r ne
  simp [MachineState.writeRegister, show r ≠ g by simpa using ne]

end Rivet.Internal
