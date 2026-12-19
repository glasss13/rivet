module
public import Rivet.Laws.Integer
import Rivet.Machine.Start

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem lockedUpdate {env : WpEnv} {r : Regs} {x : InstrState} {p : U64} {addr : Insn.Address}
    {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (plain : Plain x.saved.user) (rst : env.Restarts x) (o : Ordinary env.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : Insn.effectiveAddress addr env.env r = .ret (p,r))
    (low : p.toNat + n ≤ 2^47) (aligned : p.toNat % n = 0)
    {old : Bits (8*n)} (held : PointsTo env.space env.footprint x.mem .write p.toNat old.toBytes)
    {f : Bits (8*n) → Bits (8*n)} {Q}
    (k : Q old r {x with mem := env.space.store x.mem p.toNat (f old).toBytes}) :
    env.Runs (Insn.modifyMem .locked addr f) r x Q := by
  have size : old.toBytes.length = n := by rw [length_toBytes]; omega
  have within : Sem.crossesLine p.toNat n = false := by
    simp only [Sem.crossesLine,Physical.within,lineBytes,Bool.not_eq_false',leb_iff]
    rcases width with rfl | rfl | rfl | rfl <;> omega
  have linear : Insn.linearStart addr env.env r = .ret (p,r) := by
    refine bind_done rfl (bind_done ptr ?_)
    simp only [o.start,flat,BitVec.zero_add]
    rfl
  let loc := env.space.loc .write p.toNat old.toBytes.length
  have length : loc.length = n :=
    (List.length_map (f := x.mem.get) (as := loc)).symm.trans ((congrArg List.length held.values).trans size)
  have base : loc.headD 0 % 64 = p.toNat % 64 := by
    obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show old.toBytes.length ≠ 0 by omega)
    have pos : 0 < old.toBytes.length := by omega
    obtain ⟨a,found,_⟩ := held.at pos
    rw [Nat.add_zero] at found
    unfold loc
    rw [eq,AddressSpace.loc_succ found]
    obtain ⟨page,_,offset⟩ := AddressSpace.mapping_of_address found
    change a % 64 = _
    rw [← offset]
    unfold pageBytes
    rw [Nat.add_mod, Nat.mul_mod, show 4096 % 64 = 0 by decide, Nat.mul_zero,Nat.zero_mod,
      Nat.zero_add,Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 4096)]
  have note : Sem.noteBusLock (loc.headD 0) loc.length env.env r = .ret ((),r) := by
    have fit : Sem.crossesLine (loc.headD 0) loc.length = false := by
      rw [length,Sem.crossesLine,Physical.within,show lineBytes = 64 from rfl,base]
      exact within
    have ok : Physical.aligned (loc.headD 0) loc.length = true := by
      rw [Physical.aligned,base,length,beq_iff_eq]
      rcases width with rfl | rfl | rfl | rfl <;> omega
    rw [Sem.noteBusLock,fit,ok]
    rfl
  have div : 8*n / 8 = n := by omega
  unfold Insn.modifyMem
  simp only [beq_self_eq_true,↓reduceIte,div]
  have located {P : Loc → Regs → InstrState → Prop} (h : P loc r x) :
      env.Runs (Insn.locateLocked addr n) r x P := by
    refine .bind (.done linear ?_)
    rw [within]
    exact .bind (.done ptr (.slot (by omega) o plain rst held size low (Names.flat flat) h))
  refine .bind (located ?_)
  refine .bind (.done rfl (.bind (.done (when_done note) (.lift ?_))))
  refine ⟨permits_loc,held.writes,fun seen same => ?_⟩
  have value : Bits.zext (8*n) (seen.read (8*loc.length) loc) = old := by
    rw [length,Contents.read,List.map_congr_left (fun a h => same a (held.allows h).1),
      held.values,ofBytes_toBytes]
    simp [Bits.zext]
  have placed : loc.place (Bits.zext (8*loc.length) (f old)) = loc.zip (f old).toBytes := by
    rw [length]
    simp only [Bits.zext,BitVec.setWidth_eq]
    apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,length,div]
  change Q (Bits.zext (8*n) (seen.read (8*loc.length) loc)) r (x.write (loc.place
    (Bits.zext (8*loc.length) (f (Bits.zext (8*n) (seen.read (8*loc.length) loc))))))
  rw [value,placed]
  have sameSize : (f old).toBytes.length = old.toBytes.length := by rw [length_toBytes,length_toBytes]
  rw [AddressSpace.store,sameSize] at k
  exact k

theorem lockedWord {env : WpEnv} {r : Regs} {x : InstrState} {p : U64} {addr : Insn.Address}
    (w : Size) (plain : Plain x.saved.user) (rst : env.Restarts x) (o : Ordinary env.config r)
    (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : Insn.effectiveAddress addr env.env r = .ret (p,r))
    (low : p.toNat + w.bytes ≤ 2^47) (aligned : p.toNat % w.bytes = 0)
    {old : Bits w.bits} (held : PointsTo env.space env.footprint x.mem .write p.toNat old.toBytes)
    {f : Bits w.bits → Bits w.bits} {Q}
    (k : Q old r {x with mem := env.space.store x.mem p.toNat (f old).toBytes}) :
    env.Runs (Insn.modifyMem .locked addr f) r x Q := by
  cases w <;> exact lockedUpdate (by decide) plain rst o flat ptr low aligned held k

theorem computes_exchange {env : WpEnv} {a : IntRegs} {x : InstrState} {p : U64}
    {addr : Insn.Address} (w : Size) {src : Gpr}
    (plain : Plain x.saved.user) (rst : env.Restarts x)
    (flat : ∀ r, Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : ∀ r : Regs, intRegs r.user = a → Insn.effectiveAddress addr env.env r = .ret (p,r))
    (low : p.toNat + w.bytes ≤ 2^47) (aligned : p.toNat % w.bytes = 0)
    {old : Bits w.bits} (held : PointsTo env.space env.footprint x.mem .write p.toNat old.toBytes)
    {Q : IntRegs → Contents → Prop}
    (k : let acc := (a.gpr.get .rax).setWidth w.bits
         let val := old
         let flags := Insn.compareFlags acc val a.flags
         if acc = val then Q {a with flags} (env.space.store x.mem p.toNat (Bits.toBytes ((a.gpr.get src).setWidth w.bits)))
         else Q {a.set .rax (written w (a.gpr.get .rax) val) with flags}
           (env.space.store x.mem p.toNat old.toBytes)) :
    env.Computes (.exchange (.cmpxchg w (.mem .locked addr) (.low src))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind ?_))))))))
  refine lockedWord w plain rst o (flat r) (ptr r rfl) low aligned held ?_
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

theorem Contract.cmpxchg (pc : U64) (w : Size) (d : Displacement) (src : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.exchange (.cmpxchg w (.mem .locked d.address) (.low (reg src)))))
    (low : pc.toNat + bs.length ≤ 2^47) (valid : d.valid) (real : src ≠ .fsBase)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) w.bytes)
    (aligned : (d.pointer s (pc + BitVec.ofNat 64 bs.length)).toNat % w.bytes = 0) :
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
  refine one location fetched decoded low ?_ ?_
  · split
    · have kept := writeKept w.bytes writable new
      exact ⟨fun _ _ _ => rfl,kept.2,kept.3,kept.4,kept.5,kept.6⟩
    refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ r ne
    simp [MachineState.writeRegister,show r ≠ .rax by simpa using ne]
  intro X a v m _ _ saved env o _ rst
  have bytes : Bits.toBytes val = stream s.memory p w.bytes := by
    rw [read_bytes _ _ (by cases w <;> decide)]
    unfold val
    cases w <;> simp [Size.bytes,Size.bits]
  refine computes_exchange w o.user rst d.flat (Displacement.effective m valid)
    (writeLow m.toFlat w.bytes writable (by cases w <;> decide)) aligned (old := val)
    (by rw [bytes]; exact m.bytes (k := .write) writable) ?_
  dsimp only
  have rax : a.gpr.get .rax = s.registers .rax := m.regs .rax (by decide)
  rw [rax,m.regs src real]
  change (if acc = val then _ else _)
  split
  next eq =>
    have ok := m.toFlat.write (by cases w <;> decide) writable new
    refine ⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,m.regs,?_,?_,?_,?_,m.fs,m.xmm,m.files,m.system,m.forward⟩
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
      subOverflow acc val,m.fs,m.xmm,m.files,m.system,m.forward⟩
    change (acc - val == 0#w.bits) = false
    rw [beq_eq_false_iff_ne]
    intro eq
    exact ne (by rw [BitVec.sub_eq_iff_eq_add] at eq; simpa using eq)

end Rivet.Internal
