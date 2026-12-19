module
public import Rivet.Laws.Modify

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem computes_exchange {env : WpEnv} {r : Regs} {x : InstrState} {p : U64}
    {addr : Insn.Address} {w : Size} {src : Gpr} {lock : Insn.Lock} {old : Bits w.bits}
    (u : Update env r x addr p w old) (aligned : alignedUpdate lock p w)
    (df : r.flags.df = false)
    (retry : ∀ f : Flags, f.df = false → env.Restarts {x with saved := {x.saved with flags := f}})
    {Q : IntRegs → Contents → Prop}
    (k : let a := intRegs r.user
         let acc := (a.gpr.get .rax).setWidth w.bits
         let val := old
         let flags := Insn.compareFlags acc val a.flags
         if acc = val then Q {a with flags} (env.space.store x.mem p.toNat (Bits.toBytes ((a.gpr.get src).setWidth w.bits)))
         else Q {a.set .rax (written w (a.gpr.get .rax) val) with flags}
           (env.space.store x.mem p.toNat old.toBytes)) :
    env.Runs (Instr.exchange (.cmpxchg w (.mem lock addr) (.low src))).dispatch r x
      (fun _ r' y => y.saved = x.saved ∧ ∃ b, r' = withIntRegs r b ∧ Q b y.mem) := by
  refine .bind (.done rfl (.bind (.done rfl (.bind (u.early ?_ (.bind (.done rfl (.bind ?_))))))))
  · intro P yes
    exact .done rfl (yes _ (retry _ df))
  refine u.modify aligned.locked ?_
  dsimp only [intRegs] at k
  split at k
  next eq =>
    have yes := beq_iff_eq.mpr eq.symm
    simp only [Bits.zext,yes,↓reduceIte,bne,Bool.not_true]
    exact ⟨rfl,_,rfl,k⟩
  next ne =>
    have no := beq_eq_false_iff_ne.mpr (Ne.symm ne)
    simp only [Bits.zext,no,Bool.false_eq_true,↓reduceIte,bne,Bool.not_false]
    cases w <;> exact ⟨rfl,_,rfl,k⟩

theorem Contract.cmpxchg (pc : U64) (w : Size) (lock : Insn.Lock) (d : Displacement) (src : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.exchange (.cmpxchg w (.mem lock d.address) (.low (reg src)))))
    (low : pc.toNat + bs.length ≤ 2^47) (valid : d.valid) (real : src ≠ .fsBase)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (aligned : alignedUpdate lock (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    let acc := (s.registers .rax).setWidth w.bits
    let val := (readLittleEndian s.memory p w.bytes).setWidth w.bits
    let new := (s.registers src).setWidth w.bits
    Reaches s {registers := [.rax],memory := [Rivet.Internal.Region.written p w.bytes]}
      (· = if acc = val then
        {s with memory := s.memory.storeBytes p w.bytes (littleEndianAt new p)
                status := .running (pc + BitVec.ofNat 64 bs.length)
                zeroFlag := true, carryFlag := false, overflowFlag := false, signFlag := false}
      else
        {s.writeRegister .rax (written w (s.registers .rax) val) with
          status := .running (pc + BitVec.ofNat 64 bs.length)
          zeroFlag := false, carryFlag := decide (acc < val), overflowFlag := acc.ssubOverflow val,
          signFlag := (acc - val).msb}) := by
  intro p acc val new
  refine updateAt location fetched decoded low valid w writable (fun f => f.df = false)
    (fun _ h => h) (fun _ df _ _ _ _ => df) ?_ ?_
  · split
    · have kept := writeKept w.bytes writable new
      exact ⟨fun _ _ _ => rfl,kept.2,kept.3,kept.4,kept.5,kept.6⟩
    refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister,show r ≠ .rax by simpa using ne]
  intro X a v m fl df fault j saved env _ _ retry r now u
  have bytes : Bits.toBytes val = stream s.memory p w.bytes := by
    rw [read_bytes _ _ (by cases w <;> decide)]
    unfold val
    cases w <;> simp [Size.bytes,Size.bits]
  refine computes_exchange u aligned (by rw [show r.flags = fl from congrArg IntRegs.flags now]; exact df)
    retry (Q := fun b mem => Matches X _ {a with toIntRegs := b} {v with mem}) ?_
  dsimp only
  rw [now]
  have rax : a.gpr.get .rax = s.registers .rax := m.regs .rax (by decide)
  rw [rax,m.regs src real]
  change (if acc = val then _ else _)
  split
  next eq =>
    have ok := m.toFlat.write (by cases w <;> decide) writable new
    refine ⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,m.regs,?_,?_,?_,?_,m.fs,m.xmm,m.files,m.system,df⟩
    · change (acc - val == 0#w.bits) = true
      simp [eq]
    · exact (subCarry w acc val).trans (by simp [eq])
    · exact (msb_eq (acc-val)).trans (by simp [eq])
    · exact (subOverflow acc val).trans (by simp [eq,BitVec.ssubOverflow_eq])
  next ne =>
    have ok := m.toFlat.store writable s.memory (Bits.toBytes val)
      (by rw [length_toBytes]; exact Nat.le_refl _) (by rw [bytes,List.drop_eq_nil_of_le (by simp [stream,readSlice]),List.append_nil])
    have same : s.memory.storeBytes p w.bytes s.memory = s.memory := by
      funext q
      simp [Rivet.Memory.storeBytes]
    rw [same] at ok
    refine ⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,setReg m .rax _ _ _,?_,subCarry w acc val,msb_eq (acc-val),
      subOverflow acc val,m.fs,m.xmm,m.files,m.system,df⟩
    change (acc - val == 0#w.bits) = false
    rw [beq_eq_false_iff_ne]
    intro eq
    exact ne (by rw [BitVec.sub_eq_iff_eq_add] at eq; simpa using eq)

end Rivet.Internal
