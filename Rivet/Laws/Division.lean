module
public import Rivet.Laws.Product

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

attribute [rivet] Insn.Sign.negative Insn.Sign.magnitude Insn.negateIf

@[rivet] def quotient {n} (sg : Insn.Sign) (a : Bits (n+n)) (b : Bits n) :=
  Insn.negateIf (sg.negative a != sg.negative b)
    (sg.magnitude (2*n+1) a / sg.magnitude (2*n+1) b)

@[rivet] def remainder {n} (sg : Insn.Sign) (a : Bits (n+n)) (b : Bits n) :=
  Insn.negateIf (sg.negative a) (sg.magnitude (2*n+1) a % sg.magnitude (2*n+1) b)

theorem computes_div {env : WpEnv} {a : IntRegs} {state : InstrState}
    {sg : Insn.Sign} {w : Size32Up} {Q : IntRegs → Contents → Prop}
    {src : Source} {value : Bits w.bits} (read : Reads env a state (src.operand w.size) value)
    (safe : let x := (a.gpr.get .rdx).setWidth w.bits ++ (a.gpr.get .rax).setWidth w.bits
            let y := value
            (y.toNat == 0 || sg.overflows w.bits (quotient sg x y)) = false)
    (k : let x := (a.gpr.get .rdx).setWidth w.bits ++ (a.gpr.get .rax).setWidth w.bits
         let y := value
         ∀ f : Flags, f.df = a.flags.df → Q { (a.set .rax (((quotient sg x y).setWidth w.bits).setWidth 64)).set .rdx
           (((remainder sg x y).setWidth w.bits).setWidth 64) with flags := f } state.mem) :
    env.Computes (.arithmetic (.div sg w.size (src.operand w.size) .set)) a state Q := by
  rintro r ord rfl
  dsimp only at safe
  have noFault {c : Bool} (ok : c = false) : Sem.raiseIf c .divideError env.env r = .ret ((),r) := by
    rw [ok]; rfl
  cases w <;> refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (read r ord rfl _ (.bind ?_))))))))
  all_goals refine .done (noFault safe) ⟨trivial, fun free _ => ?_⟩ <;> cases free
  all_goals try refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩⟩⟩
  all_goals refine ⟨rfl,_,rfl,k _ ?_⟩ <;> rfl

theorem Contract.div (pc : U64) (sg : Insn.Sign) (w : Size32Up) (src : Source) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.arithmetic (.div sg w.size (src.operand w.size) .set)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (source : src.valid s (pc + BitVec.ofNat 64 bs.length) w.size)
    (safe : let x := (s.registers .rdx).setWidth w.bits ++ (s.registers .rax).setWidth w.bits
            let y := src.value s (pc + BitVec.ofNat 64 bs.length) w.size
            (y.toNat == 0 || sg.overflows w.bits (quotient sg x y)) = false) :
    let x := (s.registers .rdx).setWidth w.bits ++ (s.registers .rax).setWidth w.bits
    let y := src.value s (pc + BitVec.ofNat 64 bs.length) w.size
    Reaches s {registers := [.rax, .rdx]} (fun t => ∃ carry overflow sign zero, t =
      { (s.writeRegister .rax (((quotient sg x y).setWidth w.bits).setWidth 64)).writeRegister .rdx
          (((remainder sg x y).setWidth w.bits).setWidth 64) with
          status := .running (pc + BitVec.ofNat 64 bs.length), zeroFlag := zero, signFlag := sign, carryFlag := carry, overflowFlag := overflow }) := by
  intro x y
  refine oneOf location fetched decoded low ?_
  intro X a v m _ _ saved env o _ rst r ord now
  suffices env.Computes (.arithmetic (.div sg w.size (src.operand w.size) .set))
      {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length} ⟨saved,v.mem,false⟩
      (fun b u => Running X s {registers := [.rax,.rdx]} _ {a with toIntRegs := b} {v with mem := u}) from
    this r ord (congrArg Visible.toIntRegs now)
  refine computes_div (Source.read m source rfl rfl o.user rst) ?_ ?_
  all_goals dsimp only
  all_goals rw [show a.gpr.get .rax = _ from m.regs .rax (by decide),
    show a.gpr.get .rdx = _ from m.regs .rdx (by decide)]
  · exact safe
  intro f df
  refine ⟨_,?_,?_,f.cf,f.of,f.sf,f.zf,rfl⟩
  · refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,?_,rfl,rfl,rfl,rfl,m.fs,m.xmm,m.files,m.system,df.trans m.forward⟩
    intro g ne
    simp only [IntRegs.set, Table.get_set', MachineState.writeRegister, m.regs g ne]
    cases g <;> rfl
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ g ne
  simp at ne
  simp [MachineState.writeRegister, ne.1, ne.2]

end Rivet.Internal
