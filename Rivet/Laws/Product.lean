module
public import Rivet.Laws.Register

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

attribute [rivet] Insn.Sign.product Insn.Sign.overflows Bits.slice

theorem lowProduct {n} (sg : Insn.Sign) (x y : Bits n) :
    Bits.slice (sg.product x y) 0 n = x * y := by
  simp only [Insn.Sign.product, Bits.slice, Bits.zext, BitVec.ushiftRight_zero,
    BitVec.setWidth_mul _ _ (show n ≤ 2*n by omega)]
  cases sg <;> simp only [Insn.Sign.extend, Bits.zext, Bits.sext] <;> congr 1 <;> ext i hi <;>
    simp [BitVec.getElem_signExtend,hi,show i < 2*n by omega]

theorem computes_mul {env : WpEnv} {a : IntRegs} {state : InstrState}
    {sg : Insn.Sign} {w : Size32Up} {Q : IntRegs → Contents → Prop}
    {src : Source} {value : Bits w.bits} (read : Reads env a state (src.operand w.size) value)
    (k : let x := (a.gpr.get .rax).setWidth w.bits
         let y := value
         let z := sg.product x y
         ∀ f : Flags, f.df = a.flags.df → f.cf = sg.overflows w.bits z → f.of = f.cf →
           Q { (a.set .rax ((x * y).setWidth 64)).set .rdx ((Bits.slice z w.bits w.bits).setWidth 64)
                with flags := f } state.mem) :
    env.Computes (.arithmetic (.mul sg w.size (src.operand w.size) .set)) a state Q := by
  rintro r ord rfl
  dsimp only at k
  rw [← lowProduct sg] at k
  refine .bind (.done rfl (.bind (.done rfl (.bind (read r ord rfl _ ?_)))))
  cases w <;> refine ⟨trivial, fun free _ => ?_⟩ <;> cases free
  all_goals try refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩
  all_goals refine ⟨rfl,_,rfl,k _ ?_ ?_ ?_⟩ <;> rfl

theorem Contract.mul (pc : U64) (sg : Insn.Sign) (w : Size32Up) (src : Source) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.mul sg w.size (src.operand w.size) .set)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (source : src.valid s (pc + BitVec.ofNat 64 bs.length) w.size) :
    let x := (s.registers .rax).setWidth w.bits
    let y := src.value s (pc + BitVec.ofNat 64 bs.length) w.size
    let z := sg.product x y
    Reaches s {registers := [.rax, .rdx]} (fun t => ∃ sign zero, t =
      { (s.writeRegister .rax ((x*y).setWidth 64)).writeRegister .rdx ((Bits.slice z w.bits w.bits).setWidth 64)
        with status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := zero, signFlag := sign,
             carryFlag := sg.overflows w.bits z, overflowFlag := sg.overflows w.bits z }) := by
  intro x y z
  refine oneOf location fetched decoded low ?_
  intro X a v m _ _ saved env o _ rst r ord now
  suffices env.Computes (.arithmetic (.mul sg w.size (src.operand w.size) .set))
      {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} ⟨saved,v.mem,false⟩
      (fun b u => Running X s {registers := [.rax,.rdx]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  refine computes_mul (Source.read m source rfl rfl o.user rst) ?_
  dsimp only
  rw [show a.gpr.get .rax = _ from m.regs .rax (by decide)]
  intro f df cf ov
  refine ⟨_,?_,?_,f.sf,f.zf,rfl⟩
  · refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,?_,rfl,cf,rfl,ov.trans cf,m.fs,m.xmm,m.files,m.system,df.trans m.forward⟩
    intro g ne
    simp only [IntRegs.set, Table.get_set', MachineState.writeRegister, m.regs g ne]
    cases g <;> rfl
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ g ne
  simp at ne
  simp [MachineState.writeRegister, ne.1, ne.2]

def imul (w : Size16Up) (g : Rivet.Reg) (src : Source) (factor : Option U64) : Instr :=
  match factor with
  | none => .arithmetic (.imul w (.inPlace (reg g)) (src.operand w.size) .set)
  | some n => .arithmetic (.imulImm w (reg g) (src.operand w.size) (n.setWidth w.bits) .set)

theorem computes_imul {env : WpEnv} {a : IntRegs} {state : InstrState} {g : Rivet.Reg} {src : Source}
    {factor : Option U64} {w : Size16Up} {Q : IntRegs → Contents → Prop}
    {value : Bits w.bits} (read : Reads env a state (src.operand w.size) value)
    (k : let x := value
         let y := (factor.getD (a.gpr.get (reg g))).setWidth w.bits
         let z := Insn.Sign.signed.product x y
         ∀ f : Flags, f.df = a.flags.df → f.cf = Insn.Sign.signed.overflows w.bits z → f.of = f.cf →
           Q { a.set (reg g) (written w.size (a.gpr.get (reg g)) (x * y)) with flags := f } state.mem) :
    env.Computes (imul w g src factor) a state Q := by
  rintro r ord rfl
  dsimp only at k
  rw [← lowProduct .signed] at k
  cases factor
  case' none =>
    rw [show ∀ x y : Bits w.bits, Insn.Sign.signed.product x y = Insn.Sign.signed.product y x from
      fun x y => BitVec.mul_comm _ _] at k
    cases w <;> refine .bind (.done rfl (.bind (.done rfl (.bind (read r ord rfl _ ?_)))))
  case' some => cases w <;> refine .bind (.done rfl (.bind (read r ord rfl _ ?_)))
  all_goals refine ⟨trivial, fun free _ => ?_⟩ <;> cases free
  all_goals try refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩
  all_goals refine ⟨rfl,_,rfl,k _ ?_ ?_ ?_⟩ <;> rfl

attribute [rivet] Option.getD

theorem Contract.imul (pc : U64) (w : Size16Up) (g : Rivet.Reg) (src : Source) (factor : Option U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (Internal.imul w g src factor))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (real : g ≠ .fsBase) (source : src.valid s (pc + BitVec.ofNat 64 bs.length) w.size) :
    let x := src.value s (pc + BitVec.ofNat 64 bs.length) w.size
    let y := (factor.getD (s.registers g)).setWidth w.bits
    let z := Insn.Sign.signed.product x y
    Reaches s {registers := [g]} (fun t => ∃ sign zero, t =
      { s.writeRegister g (written w.size (s.registers g) (x*y))
        with status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := zero, signFlag := sign,
             carryFlag := Insn.Sign.signed.overflows w.bits z, overflowFlag := Insn.Sign.signed.overflows w.bits z }) := by
  intro x y z
  refine oneOf location fetched decoded low ?_
  intro X a v m _ _ saved env o _ rst r ord now
  suffices env.Computes (Internal.imul w g src factor)
      {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} ⟨saved,v.mem,false⟩
      (fun b u => Running X s {registers := [g]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  refine computes_imul (Source.read m source rfl rfl o.user rst) ?_
  dsimp only
  rw [m.regs g real]
  intro f df cf ov
  refine ⟨_,?_,?_,f.sf,f.zf,rfl⟩
  · exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,setReg m g (written w.size (s.registers g) (x*y)) _ _,rfl,cf,rfl,ov.trans cf,
      by simp [MachineState.writeRegister,Ne.symm real,m.fs],m.xmm,m.files,m.system,df.trans m.forward⟩
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ r ne
  simp [MachineState.writeRegister, show r ≠ g by simpa using ne]

end Rivet.Internal
