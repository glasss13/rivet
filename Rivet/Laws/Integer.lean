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
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system⟩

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
  refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,?_,subCarry x y,rfl,rfl,m.fs,m.xmm,m.files,m.system⟩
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
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system⟩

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
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system⟩

end Rivet.Internal
