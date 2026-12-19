module
public import Rivet.Laws.Instructions
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

@[rivet] def aluFlags {n} (op : Insn.AluOp) (x y z : Bits n) : Flags :=
  match op.flags x y z with
  | .exact set | .leaving set .. => set defaultFlags

attribute [rivet] Insn.AluOp.apply Insn.AluOp.flags Insn.logicFlags

attribute [rivet] Size32Up.bytes Size32Up.bits Size32Up.size Size.bits

def arith (w : Size) (op : Insn.AluOp) (g : Rivet.Reg) (src : Input) : Instr :=
  .arithmetic (.alu op w (.inPlace (.reg (.low (reg g)) (src.operand w))) .set)

theorem computes_alu {w : Size} {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {op : Insn.AluOp} {Q : IntRegs → Contents → Prop}
    {arg : Insn.RegMemImm w} {value : Bits w.bits}
    (read : ∀ r : Regs, Ordinary env.config r → intRegs r.user = a →
      ∀ P : Bits w.bits → Regs → InstrState → Prop, P value r state → env.Runs arg.read r state P)
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let y := value
         let z := op.apply x y
         ∀ f : Flags, f.df = a.flags.df → f.zf = (z == 0#w.bits) → f.cf = (aluFlags op x y z).cf →
           f.sf = Bits.msb z → f.of = (aluFlags op x y z).of →
           Q {a.set (reg g) (written w (a.gpr.get (reg g)) z) with flags := f} state.mem) :
    env.Computes (.arithmetic (.alu op w (.inPlace (.reg (.low (reg g)) arg)) .set)) a state Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (read r o rfl _ ?_)))
  let x := (r.gpr.get (reg g)).setWidth w.bits
  let y := value
  cases op
  case add =>
    have post := k (Insn.addFlags x y (x + y) r.flags) rfl rfl rfl rfl rfl
    cases w <;> exact ⟨rfl,_,rfl,post⟩
  case sub =>
    have post := k (Insn.subFlags x y (x - y) r.flags) rfl rfl rfl rfl rfl
    cases w <;> exact ⟨rfl,_,rfl,post⟩
  all_goals cases w <;> refine ⟨trivial, fun free _ => ?_⟩
  all_goals cases free
  all_goals first
    | refine ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩ <;> rfl
    | refine ⟨trivial, fun _ _ => ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩⟩ <;> rfl

theorem Contract.alu (pc : BitVec 64) (w : Size) (op : Insn.AluOp) (g : Rivet.Reg) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (arith w op g src)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (source : src.valid) :
    let x := (s.registers g).setWidth w.bits
    let y := (src.read s.registers).setWidth w.bits
    let z := op.apply x y
    Reaches s {registers := [g]} (· = { s.writeRegister g (written w (s.registers g) z) with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := z == 0#w.bits,
      signFlag := Bits.msb z, carryFlag := (aluFlags op x y z).cf, overflowFlag := (aluFlags op x y z).of }) := by
  intro x y z
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m f j saved env o _ rst
  refine computes_alu (value := (src.read s.registers).setWidth w.bits) ?_ ?_
  · intro r ord now P k
    rw [← src.value m source,← show r.gpr = a.gpr from congrArg IntRegs.gpr now] at k
    cases src <;> exact .done rfl k
  dsimp only
  rw [m.regs g real]
  intro fl df zero carry sign overflow
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (written w (s.registers g) z) _ _,zero,carry,sign,overflow,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩

attribute [rivet] Insn.CarryOp.apply Insn.CarryOp.flags

def carryInstr (w : Size) (op : Insn.CarryOp) (g : Rivet.Reg) (src : Input) : Instr :=
  .arithmetic (.withCarry op w (.inPlace (.reg (.low (reg g)) (src.operand w))))

theorem computes_carry {w : Size} {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {op : Insn.CarryOp} {src : Input} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let y := (src.read (fun r => a.gpr.get (reg r))).setWidth w.bits
         let z := op.apply a.flags.cf x y
         ∀ f : Flags, f.df = a.flags.df → f.zf = (z == 0#w.bits) → f.cf = (op.flags x y z defaultFlags).cf →
           f.sf = Bits.msb z → f.of = (op.flags x y z defaultFlags).of →
           Q {a.set (reg g) (written w (a.gpr.get (reg g)) z) with flags := f} state.mem) :
    env.Computes (carryInstr w op g src) a state Q := by
  rintro r _ rfl
  cases op <;> cases w <;> cases src <;> refine ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩ <;> rfl

theorem Contract.carry (pc : BitVec 64) (w : Size) (op : Insn.CarryOp) (g : Rivet.Reg) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (carryInstr w op g src)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) (source : src.valid) :
    let x := (s.registers g).setWidth w.bits
    let y := (src.read s.registers).setWidth w.bits
    let z := op.apply s.carryFlag x y
    Reaches s {registers := [g]} (· = { s.writeRegister g (written w (s.registers g) z) with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := z == 0#w.bits,
      signFlag := Bits.msb z, carryFlag := (op.flags x y z defaultFlags).cf, overflowFlag := (op.flags x y z defaultFlags).of }) := by
  intro x y z
  refine one location fetched decoded low ?_ ?_
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister, show r ≠ g by simpa using ne]
  intro X a v m f j saved env o _ rst
  apply computes_carry
  dsimp only
  rw [src.value m source,m.regs g real,m.cf]
  intro fl df zero carry sign overflow
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (written w (s.registers g) z) _ _,zero,carry,sign,overflow,
    by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩

attribute [rivet] Insn.ShiftOp.apply Insn.PlainShift.op Insn.ShiftOp.carry Insn.countBits Bits.sshiftRight

@[rivet] theorem shiftCount (n : BitVec 8) (k : Nat) :
    Bits.field n 0 k = (n.setWidth k).toNat := by
  simp [Bits.field, Bits.slice, Bits.zext]

attribute [rivet] Insn.movedFlags

@[rivet] def shiftByte (n : Insn.ShiftCount) (rcx : U64) : Bits 8 :=
  match n with
  | .cl => rcx.setWidth 8
  | .imm k => k

@[rivet] def rotates : Insn.ShiftOp → Bool
  | .rol | .ror => true
  | _ => false

def shift (w : Size32Up) (op : Insn.ShiftOp) (g : Rivet.Reg) (n : Insn.ShiftCount) : Instr :=
  .shift (.shift op w.size (.inPlace (.reg (.low (reg g)))) n .set)

theorem computes_shift {w : Size32Up} {env : WpEnv} {a : IntRegs} {state : InstrState}
    {op : Insn.ShiftOp} {g : Rivet.Reg} {n : Insn.ShiftCount} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let count := Bits.field (shiftByte n (a.gpr.get .rcx)) 0 (Insn.countBits w.size)
         let z := op.apply x count
         ∀ f : Flags, f.df = a.flags.df → f.zf = (if count == 0 || rotates op then a.flags.zf else z == 0#w.bits) →
           f.cf = (if count == 0 then a.flags.cf else op.carry x z count) →
           f.sf = (if count == 0 || rotates op then a.flags.sf else Bits.msb z) →
           f.of = (if count == 0 then a.flags.of else if count == 1 then
             (Insn.movedFlags x z (op.carry x z count) a.flags).of else f.of) →
           Q {a.set (reg g) (z.setWidth 64) with flags := f} state.mem) :
    env.Computes (shift w op g n) a state Q := by
  rintro r _ rfl
  suffices env.Runs (Insn.shiftWithFlags n (Bits.field (shiftByte n ((intRegs r.user).gpr.get .rcx)) 0 (Insn.countBits w.size))
    (fun a => op.apply a (Bits.field (shiftByte n ((intRegs r.user).gpr.get .rcx)) 0 (Insn.countBits w.size)))
    (.inPlace (.reg (.low (reg g))) : Insn.Ndd (Insn.RegMem w.size) (Insn.RegMem w.size))
    (fun a x => do
      let count := Bits.field (shiftByte n ((intRegs r.user).gpr.get .rcx)) 0 (Insn.countBits w.size)
      Insn.FlagEffect.write (op.flags a x count (op.carry a x count) n.isConstant
        (← op.loose w.bits count)) .set)) r state (fun _ t y => y.saved = state.saved ∧ ∃ b, t = withIntRegs r b ∧ Q b y.mem) by
    cases n <;> exact this
  generalize h : Bits.field (shiftByte n ((intRegs r.user).gpr.get .rcx)) 0 (Insn.countBits w.size) = count at k ⊢
  have small : (w.bits ≤ᵇ count) = false := by
    rw [← h]
    cases w <;> simp [Bits.field,Insn.countBits,Size32Up.size,Size32Up.bits, Size.bits,
      Bool.eq_false_iff,leb_iff,Bits.toNat] <;> omega
  cases count
  · cases w <;> exact ⟨rfl,_,rfl,k _ rfl rfl rfl rfl rfl⟩
  case succ i =>
    cases op <;> simp only [Insn.ShiftOp.loose,small,Bool.false_and]
    all_goals cases i <;> cases w <;> cases n
    all_goals try refine ⟨trivial,fun loose _ => ?_⟩; cases loose
    all_goals try refine ⟨trivial,fun free _ => ?_⟩; cases free
    all_goals first
      | refine ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩ <;> rfl
      | refine ⟨trivial, fun _ _ => ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩⟩ <;> rfl
      | refine ⟨trivial, fun _ _ => ⟨trivial,fun _ _ => ⟨rfl,_,rfl,k _ ?_ ?_ ?_ ?_ ?_⟩⟩⟩ <;> rfl

theorem Contract.shift (pc : BitVec 64) (w : Size32Up) (op : Insn.ShiftOp) (g : Rivet.Reg)
    (n : Insn.ShiftCount) (s : MachineState) {bs : List Byte}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (Internal.shift w op g n)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (real : g ≠ .fsBase) :
    let x := (s.registers g).setWidth w.bits
    let count := Bits.field (shiftByte n (s.registers .rcx)) 0 (Insn.countBits w.size)
    let z := op.apply x count
    Reaches s {registers := [g]} (fun t => ∃ free, t = { s.writeRegister g (z.setWidth 64) with
      status := .running (pc + BitVec.ofNat 64 bs.length),
      zeroFlag := if count == 0 || rotates op then s.zeroFlag else z == 0#w.bits,
      signFlag := if count == 0 || rotates op then s.signFlag else Bits.msb z,
      carryFlag := if count == 0 then s.carryFlag else op.carry x z count,
      overflowFlag := if count == 0 then s.overflowFlag else if count == 1 then
        (Insn.movedFlags x z (op.carry x z count) defaultFlags).of else free }) := by
  intro x count z
  refine oneOf location fetched decoded low ?_
  intro X a v m f j saved env o eq restarts r ord now
  suffices env.Computes (Internal.shift w op g n) { a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length }
      ⟨saved, v.mem, false⟩ (fun b u => Running X s {registers := [g]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  apply computes_shift
  dsimp only
  rw [m.regs g real,show a.gpr.get .rcx = s.registers .rcx from m.regs .rcx (by decide),m.zf,m.cf,m.sf,m.ov]
  intro fl df zero carry sign overflow
  refine ⟨_,?_,?_,fl.of,rfl⟩
  · exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (z.setWidth 64) _ _,zero,carry,sign,overflow,
      by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ r ne
  simp [MachineState.writeRegister, show r ≠ g by simpa using ne]

theorem subCarry (w : Size) (x y : Bits w.bits) :
    (Insn.subFlags x y (x - y) defaultFlags).cf = decide (x < y) := by
  change Bits.msb ((~~~x &&& y) ||| ((~~~x ||| y) &&& (x - y))) = _
  rw [msb_eq]
  apply Bool.eq_iff_iff.mpr
  revert x y
  cases w <;> simp only [Size.bits] <;> intro x y
  all_goals simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  all_goals simp only [Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', BitVec.msb_eq_decide, decide_eq_true_eq,
    decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_sub]
  all_goals omega

theorem subOverflow {n} (x y : Bits n) :
    (Insn.compareFlags x y defaultFlags).of = x.ssubOverflow y := by
  change Bits.msb ((x ^^^ y) &&& (x ^^^ (x - y))) = _
  rw [msb_eq,BitVec.msb_and,BitVec.msb_xor,BitVec.msb_xor,BitVec.ssubOverflow_eq]
  cases BitVec.msb x <;> cases BitVec.msb y <;> cases BitVec.msb (x - y) <;> decide

theorem computes_cmp {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg}
    {w : Size} {src : Input} {Q : IntRegs → Contents → Prop}
    (k : let x := (a.gpr.get (reg g)).setWidth w.bits
         let y := (src.read (fun r => a.gpr.get (reg r))).setWidth w.bits
         Q {a with flags := Insn.compareFlags x y a.flags} state.mem) :
    env.Computes (.arithmetic (.cmp w (.reg (.low (reg g)) (src.operand w)))) a state Q := by
  rintro r _ rfl
  cases src <;> cases w <;> exact ⟨rfl,_,rfl,k⟩

theorem Contract.cmp (pc : BitVec 64) (w : Size) (g : Rivet.Reg) (src : Input) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.cmp w (.reg (.low (reg g)) (src.operand w)))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid) :
    let x := (s.registers g).setWidth w.bits
    let y := (src.read s.registers).setWidth w.bits
    Reaches s {} (· = { s with
      status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := x == y,
      signFlag := (x-y).msb, carryFlag := decide (x < y),
      overflowFlag := x.ssubOverflow y }) := by
  intro x y
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst
  apply computes_cmp
  dsimp only
  rw [src.value m source,m.regs g real]
  refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,?_,subCarry w x y,msb_eq (x - y),subOverflow x y,m.fs,m.xmm,m.files,m.system,m.forward⟩
  change (x - y == 0#w.bits) = (x == y)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [eq_comm, BitVec.eq_sub_iff_add_eq, BitVec.zero_add, eq_comm]

theorem Contract.nop (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.move .nop)) (low : pc.toNat + bs.length ≤ 2 ^ 47) :
    Reaches s {} (· = {s with status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst r ord eq
  refine ⟨rfl,intRegs r.user,rfl,?_⟩
  rw [eq]
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

end Rivet.Internal
