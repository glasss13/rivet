module
public import Rivet.Laws.Instructions
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

@[rivet] def flags {n} (op : Insn.AluOp) (x y z : Bits n) : Bool × Bool :=
  match op with
  | .add => ((Insn.addFlags x y z defaultFlags).cf, (Insn.addFlags x y z defaultFlags).of)
  | .sub => ((Insn.subFlags x y z defaultFlags).cf, (Insn.subFlags x y z defaultFlags).of)
  | _ => (false,false)

attribute [rivet] Insn.AluOp.apply

attribute [rivet] Size32Up.bits Size32Up.size Size.bits

def arith (w : Size32Up) (op : Insn.AluOp) (g : Rivet.Reg) (src : Input) : Instr :=
  .arithmetic (.alu op w.size (.inPlace (.reg (.low (reg g)) (src.operand w.size))) .set)

theorem computes_alu {w : Size32Up} {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {op : Insn.AluOp} {src : Input} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let y := (src.read (fun r => a.gpr.get (reg r))).setWidth w.bits
         let z := op.apply x y
         ∀ f : Flags, f.zf = (z == 0#w.bits) → f.cf = (flags op x y z).1 →
           f.sf = Bits.msb z → f.of = (flags op x y z).2 →
           Q {a.set (reg g) (z.setWidth 64) with flags := f} state.mem) :
    env.Computes (arith w op g src) a state Q := by
  rintro r _ rfl
  let x := (r.gpr.get (reg g)).setWidth w.bits
  let y := (src.read (fun i => r.gpr.get (reg i))).setWidth w.bits
  cases op
  case add =>
    have post := k (Insn.addFlags x y (x + y) r.flags) rfl rfl rfl rfl
    cases w <;> cases src <;> exact ⟨rfl,_,rfl,post⟩
  case sub =>
    have post := k (Insn.subFlags x y (x - y) r.flags) rfl rfl rfl rfl
    cases w <;> cases src <;> exact ⟨rfl,_,rfl,post⟩
  all_goals cases w <;> cases src <;> refine ⟨trivial, fun free _ => ?_⟩
  all_goals cases free
  all_goals first
    | exact ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩
    | exact ⟨trivial, fun _ _ => ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩⟩

theorem Contract.alu (pc : BitVec 64) (w : Size32Up) (op : Insn.AluOp) (g : Rivet.Reg) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (arith w op g src)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (source : src.valid) :
    let x := (s.registers g).setWidth w.bits
    let y := (src.read s.registers).setWidth w.bits
    let z := op.apply x y
    Reaches s {registers := [g]} (· = { s.writeRegister g (z.setWidth 64) with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := z == 0#w.bits,
      signFlag := Bits.msb z, carryFlag := (flags op x y z).1, overflowFlag := (flags op x y z).2 }) := by
  intro x y z
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m f j saved env o _ rst
  apply computes_alu
  dsimp only
  rw [src.value m source,m.regs g real]
  intro fl zero carry sign overflow
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (z.setWidth 64) _ _,zero,carry,sign,overflow,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.stdout,m.system⟩

attribute [rivet] Insn.ShiftOp.apply Insn.PlainShift.op Insn.ShiftOp.carry Insn.countBits Bits.sshiftRight

@[rivet] theorem shiftCount (n : BitVec 8) (k : Nat) :
    Bits.field n 0 k = (n.setWidth k).toNat := by
  simp [Bits.field, Bits.slice, Bits.zext]

@[rivet] def shiftOverflow {m} (op : Insn.PlainShift) (count : Nat) (x z : Bits m) (old free : Bool) :=
  if count == 0 then old else if count == 1 then
    match op with
    | .sar => free
    | _ => Bits.msb x != Bits.msb z
  else free

def shift (w : Size32Up) (op : Insn.PlainShift) (g : Rivet.Reg) (n : BitVec 8) : Instr :=
  .shift (.shift op.op w.size (.inPlace (.reg (.low (reg g)))) (.imm n) .set)

theorem computes_shift {w : Size32Up} {env : WpEnv} {a : IntRegs} {state : InstrState}
    {op : Insn.PlainShift} {g : Rivet.Reg} {n : BitVec 8} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let count := Bits.field n 0 (Insn.countBits w.size)
         let z := op.op.apply x count
         ∀ f : Flags, f.zf = (if count == 0 then a.flags.zf else z == 0#w.bits) →
           f.cf = (if count == 0 then a.flags.cf else op.op.carry x z count) →
           f.sf = (if count == 0 then a.flags.sf else Bits.msb z) →
           f.of = shiftOverflow op count x z a.flags.of f.of →
           Q {a.set (reg g) (z.setWidth 64) with flags := f} state.mem) :
    env.Computes (shift w op g n) a state Q := by
  rintro r _ rfl
  change env.Runs (Insn.shiftWithFlags (.imm n) (Bits.field n 0 (Insn.countBits w.size))
    (fun a => op.op.apply a (Bits.field n 0 (Insn.countBits w.size)))
    (.inPlace (.reg (.low (reg g))) : Insn.Ndd (Insn.RegMem w.size) (Insn.RegMem w.size))
    (fun a x => do
      let count := Bits.field n 0 (Insn.countBits w.size)
      Insn.FlagEffect.write (op.op.flags a x count (op.op.carry a x count) true
        (← op.op.loose w.bits count)) .set)) r state _
  generalize h : Bits.field n 0 (Insn.countBits w.size) = count at k ⊢
  have small : (w.bits ≤ᵇ count) = false := by
    rw [← h]
    cases w <;> simp [Bits.field,Insn.countBits,Size32Up.size,Size32Up.bits, Size.bits,
      Bool.eq_false_iff,leb_iff,Bits.toNat] <;> omega
  cases count
  · cases w <;> exact ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩
  case succ i =>
    cases op <;> simp only [Insn.PlainShift.op,Insn.ShiftOp.loose,small,Bool.false_and]
    all_goals cases i <;> cases w
    all_goals try refine ⟨trivial,fun loose _ => ?_⟩; cases loose
    all_goals try refine ⟨trivial,fun free _ => ?_⟩; cases free
    all_goals first
      | exact ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩
      | exact ⟨trivial, fun _ _ => ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩⟩
      | exact ⟨trivial, fun _ _ => ⟨trivial,fun _ _ => ⟨rfl,_,rfl,k _ rfl rfl rfl rfl⟩⟩⟩

theorem Contract.shift (pc : BitVec 64) (w : Size32Up) (op : Insn.PlainShift) (g : Rivet.Reg)
    (n : BitVec 8) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (Internal.shift w op g n)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    let x := (s.registers g).setWidth w.bits
    let count := Bits.field n 0 (Insn.countBits w.size)
    let z := op.op.apply x count
    Reaches s {registers := [g]} (fun t => ∃ free, t = { s.writeRegister g (z.setWidth 64) with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := if count == 0 then s.zeroFlag else z == 0#w.bits,
      signFlag := if count == 0 then s.signFlag else Bits.msb z,
      carryFlag := if count == 0 then s.carryFlag else op.op.carry x z count,
      overflowFlag := shiftOverflow op count x z s.overflowFlag free }) := by
  intro x count z
  refine oneOf location fetched decoded low ?_
  intro X a v m f j saved env o eq restarts r ord now
  suffices env.Computes (Internal.shift w op g n) { a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length }
      ⟨saved, v.mem, false⟩ (fun b u => Running X s {registers := [g]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  apply computes_shift
  dsimp only
  rw [m.regs g real,m.zf,m.cf,m.sf,m.ov]
  intro fl zero carry sign overflow
  refine ⟨_,?_,?_,fl.of,rfl⟩
  · exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (z.setWidth 64) _ _,zero,carry,sign,overflow,
      by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.stdout,m.system⟩
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ r ne
  simp [MachineState.writeRegister, show r ≠ g by simpa using ne]

theorem subCarry (x y : U64) :
    (Insn.subFlags x y (x - y) defaultFlags).cf = decide (x < y) := by
  change BitVec.msb ((~~~x &&& y) ||| ((~~~x ||| y) &&& (x - y))) = _
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  simp only [Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', BitVec.msb_eq_decide, decide_eq_true_eq,
    decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_sub]
  omega

theorem computes_cmp {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {src : Input} {Q : IntRegs → Contents → Prop}
    (k : let x := a.gpr.get (reg g)
         let y := src.read (fun r => a.gpr.get (reg r))
         Q {a with flags := Insn.compareFlags x y a.flags} state.mem) :
    env.Computes (.arithmetic (.cmp .b64 (.reg (.low (reg g)) (src.operand .b64)))) a state Q := by
  rintro r _ rfl
  cases src <;> exact ⟨rfl,_,rfl,k⟩

theorem Contract.cmp (pc : BitVec 64) (g : Rivet.Reg) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.cmp .b64 (.reg (.low (reg g)) (src.operand .b64)))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid) :
    let x := s.registers g
    let y := src.read s.registers
    Reaches s {} (· = { s with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := x == y,
      signFlag := (x-y).msb, carryFlag := decide (x < y),
      overflowFlag := (Insn.compareFlags x y defaultFlags).of }) := by
  intro x y
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst
  apply computes_cmp
  dsimp only
  rw [src.value m source,m.regs g real]
  refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,?_,subCarry x y,rfl,rfl,m.fs,m.xmm,m.stdout,m.system⟩
  change (x - y == 0#64) = (x == y)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem Contract.nop (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move .nop)) (low : pc.toNat + bs.length ≤ 2 ^ 47) :
    Reaches s {} (· = {s with status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst r ord eq
  refine ⟨rfl,intRegs r.user,rfl,?_⟩
  rw [eq]
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.stdout,m.system⟩

theorem computes_lea {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg} {d : U64}
    {Q : IntRegs → Contents → Prop} (k : Q (a.set (reg g) (a.rip + d)) state.mem) :
    env.Computes (.move (.lea .b64 (reg g) ⟨.ds,.rip,d,.b64⟩)) a state Q := by
  rintro r _ rfl
  exact ⟨rfl,_,rfl,k⟩

theorem Contract.lea (pc : BitVec 64) (g : Rivet.Reg) (d : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move (.lea .b64 (reg g) ⟨.ds,.rip,d,.b64⟩)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) :
    let next := pc + BitVec.ofNat 64 bs.length
    Reaches s {registers := [g]} (· = {s.writeRegister g (next+d) with status := .running next}) := by
  intro next
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m f j saved env o _ rst
  apply computes_lea
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (next+d) _ _,m.zf,m.cf,m.sf,m.ov,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.stdout,m.system⟩

end Rivet.Internal
