module
public import Rivet.Laws.Instructions
public import Rivet.Machine.Wide

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem sseEnabled {env : Sem.Env} {r : Regs} {h} (o : Ordinary h r) :
    Insn.requireSimd .legacy env r = .ret ((),r) := by
  have sse : r.cr4.osfxsr = true := (Bool.and_eq_true_iff.mp o.system.sse).1
  have cr : r.cr0 = userCr0 := o.system.cr0
  unfold Insn.requireSimd
  refine bind_done rfl ?_
  simp only [sse,cr, Bool.true_and]
  rfl

theorem splice128 (x y : Bits 512) (n : Nat) (wide : 128 ≤ n) :
    Bits.zext 128 (Bits.splice x 0 (Bits.zext n y)) = Bits.zext 128 y := by
  ext i hi
  simp [Bits.splice,Bits.zext,Bits.slice,show i < n by omega,show i < 512 by omega]

theorem xmmWrite {r : Regs} {env : WpEnv} {state : InstrState} {Q} {dst : Xmm} {value : Bits 128}
    (k : ∀ vec : Table VReg (Bits 512),
      (∀ i, (vec.get (xmmIndex i)).zext 128 = if i = dst then value else (r.vec.get (xmmIndex i)).zext 128) →
      Q () {r with vec := vec} state) :
    env.Runs (Insn.writeVec .legacy (xmmIndex dst) value) r state Q := by
  refine .done rfl (k _ ?_)
  intro i
  have distinct : xmmIndex i = xmmIndex dst ↔ i = dst := by cases i <;> cases dst <;> decide
  dsimp only
  simp only [Table.get_set',distinct]
  split
  · rw [splice128 _ _ _ (by split <;> decide)]
    ext j hj
    simp [Bits.splice,Bits.zext,Bits.slice,show j < 512 by omega]
  rfl

theorem fillLanes (old value : Bits 128) (w k : Nat) (bound : w*k ≤ 128) (j : Nat) (hj : j < w*k) :
    (Insn.setLanes old ((List.range k).map fun i => (i,value.lane w i))).getLsbD j = value.getLsbD j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ,List.map_append,Insn.setLanes,List.foldl_append]
    simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.mul_succ] at *
    have h := ih (by omega)
    unfold Insn.setLanes at h
    generalize hx : List.foldl _ old _ = x at h ⊢
    by_cases before : j < w*k
    · simp [Bits.splice,Bits.zext,BitVec.getLsbD_shiftLeft, before, h j before]
    have lo : w*k ≤ j := by omega
    have lt : j < 128 := by omega
    have inside : j-w*k < w := by omega
    simp [Bits.splice,Bits.zext,Bits.slice,Bits.lane,
      before,lt,inside,Nat.add_sub_of_le lo]

theorem writeLanes128 {env : WpEnv} {r : Regs} {state : InstrState} {Q} {dst : Xmm} {value : Bits 128}
    (w : Size)
    (k : ∀ vec : Table VReg (Bits 512),
      (∀ i, (vec.get (xmmIndex i)).zext 128 = if i = dst then value else (r.vec.get (xmmIndex i)).zext 128) →
      Q () {r with vec := vec} state) :
    env.Runs (Insn.writeLanes (.whole .legacy .v128 w) (xmmIndex dst) value) r state Q := by
  have n : w.bits * (128/w.bits) = 128 := by cases w <;> decide
  have fill : Insn.setLanes ((r.vec.get (xmmIndex dst)).zext 128)
      ((List.range (128/w.bits)).map fun i => (i,value.lane w.bits i)) = value := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact fillLanes _ _ _ _ (Nat.le_of_eq n) j (by omega)
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  change env.Runs (Insn.writeVec .legacy (xmmIndex dst) (Bits.zext 128 (Insn.setLanes
    ((r.vec.get (xmmIndex dst)).zext 128) ((List.range (128/w.bits)).map fun i => (i,value.lane w.bits i))))) r state Q
  rw [fill]
  exact xmmWrite k
theorem oneXmm {pc : U64} {bs : List Byte} {s : MachineState} {i : Instr} {dst : Xmm} {value : Bits 128}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs i) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (exec : ∀ {X a v}, Matches X s a v → ∀ onFault j saved,
      let env : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, ⟨X.config.cfg.cpu j, saved⟩⟩
      Ordinary X.config saved → env.Restarts ⟨saved,v.mem,false⟩ → ∀ r, Ordinary X.config r →
      visible r.user = {a with rip := pc + BitVec.ofNat 64 bs.length} →
      ∀ Q, (∀ vec : Table VReg (Bits 512),
        (∀ i, (vec.get (xmmIndex i)).zext 128 = if i = dst then value else (r.vec.get (xmmIndex i)).zext 128) →
        Q () {r with vec := vec} ⟨saved,v.mem,false⟩) →
        env.Runs i.dispatch r ⟨saved,v.mem,false⟩ Q) :
    Reaches s {xmm := [dst]} (· = {s with
      xmmRegisters := fun i => if i = dst then value else s.xmmRegisters i
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine oneUpdate location fetched decoded low ?_
  intro X a v m f j saved env o _ rst r ord now
  refine exec m f j saved o rst r ord now _ ?_
  intro vs changed
  refine ⟨rfl,intRegs r.user,vs,rfl,_,?_,?_,rfl⟩
  · rw [show intRegs r.user = _ from congrArg Visible.toIntRegs now]
    refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,?_,m.files,m.system,m.forward⟩
    intro i
    dsimp only
    rw [changed]
    rw [show r.vec = a.vec from congrArg Visible.vec now,m.xmm]
  refine ⟨fun _ _ _ => rfl,?_,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ i ne
  simp [show i ≠ dst by simpa using ne]

theorem Contract.movd (pc : U64) (w : Size32Up) (dst : Xmm) (src : Rivet.Reg) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.simdMove (.movFromInt .legacy w.embed (xmmIndex dst) (.reg (reg src)))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (source : src ≠ .fsBase) :
    let value := ((s.registers src).setWidth w.bits).setWidth 128
    Reaches s {xmm := [dst]} (· = {s with
      xmmRegisters := fun i => if i = dst then value else s.xmmRegisters i
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  intro value
  refine oneXmm location fetched decoded low ?_
  intro X a v m f j saved env o rst r ord now Q k
  refine .bind (.done (sseEnabled ord) (.bind (.done rfl ?_)))
  have regs : r.gpr = a.gpr := congrArg (fun z : Visible => z.gpr) now
  unfold value at k
  rw [← m.regs src source,← regs] at k
  cases w <;> exact xmmWrite k

inductive VectorOp
  | xorps | pxor
  | punpcklbw
  | pshufd (order : Byte)
  | pshuflw (order : Byte)
  | copy (alignment : Insn.Alignment) (lane : Insn.Lane)

def VectorOp.instruction (dst src : VReg) : VectorOp → Instr
  | .pxor => .simdInt (.binary .pxor .b64 (.vec (.legacy dst (.reg src))))
  | .xorps => .simdInt (.floatLogic .xor .single (.legacy dst (.reg src)))
  | .punpcklbw => .simdShuffle (.unpck .low .b8 (.vec (.legacy dst (.reg src))))
  | .pshufd n => .simdShuffle (.shuffle .pshufd (.vec (.legacy dst (.reg src))) n)
  | .pshuflw n => .simdShuffle (.shuffle .pshuflw (.vec (.legacy dst (.reg src))) n)
  | .copy alignment lane => .simdMove (.mov alignment lane .legacy dst (.reg src))

@[rivet] def VectorOp.result (x y : Bits 128) : VectorOp → Bits 128
  | .pxor => Insn.zipLanes 64 (fun a b => a ^^^ b) x y
  | .xorps => Insn.zipLanes 32 (fun a b => a ^^^ b) x y
  | .punpcklbw => Insn.zipLanes 128 (Insn.unpackBlock .low 8) x y
  | .pshufd n => Insn.ShuffleOp.pshufd.apply n y
  | .pshuflw n => Insn.ShuffleOp.pshuflw.apply n y
  | .copy .. => y

theorem Contract.xmm (pc : U64) (op : VectorOp) (dst src : Xmm) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (op.instruction (xmmIndex dst) (xmmIndex src)))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) :
    let value := op.result (s.xmmRegisters dst) (s.xmmRegisters src)
    Reaches s {xmm := [dst]} (· = {s with
      xmmRegisters := fun i => if i = dst then value else s.xmmRegisters i
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  intro value
  refine oneXmm location fetched decoded low ?_
  intro X a v m f j saved env o rst r ord now Q k
  unfold value at k
  rw [← m.xmm src,← m.xmm dst,← show r.vec = a.vec from congrArg Visible.vec now] at k
  cases op
  all_goals refine .bind (.done (sseEnabled ord) ?_)
  case copy alignment lane => refine .bind (.done rfl ?_); exact writeLanes128 lane.size k
  all_goals refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl ?_)))))
  case pxor => exact writeLanes128 .b64 k
  case xorps => exact writeLanes128 .b32 k
  case punpcklbw => exact writeLanes128 .b8 k
  case pshufd => exact writeLanes128 .b32 k
  case pshuflw => exact writeLanes128 .b16 k

@[rivet] def alignmentOk (p : U64) : Insn.Alignment → Prop
  | .aligned => p.toNat % 16 = 0
  | .unaligned => True

def moveKind : Insn.Alignment → Atomicity
  | .aligned => .alignedMove
  | .unaligned => .move

theorem alignedMove {r : Regs} {env : Sem.Env} {h : UserConfig} {addr : Insn.Address} {p : U64}
    (o : Ordinary h r) (flat : Segmentation.longModeBase r addr.seg = 0#64)
    (ptr : Insn.effectiveAddress addr env r = .ret (p,r)) (lane : Size)
    {alignment : Insn.Alignment} (aligned : alignmentOk p alignment) :
    Insn.checkMoveAlignment alignment (.whole .legacy .v128 lane) addr env r =
      .ret (moveKind alignment,r) := by
  have linear : Insn.linearStart addr env r = .ret (p,r) := by
    refine bind_done rfl (bind_done ptr ?_)
    simp only [o.start,flat,BitVec.zero_add]
    rfl
  cases alignment
  · cases lane <;> rfl
  · have good : Insn.requireAligned addr 16 env r = .ret ((),r) := by
      refine bind_done linear ?_
      change p.toNat % 16 = 0 at aligned
      rw [aligned]
      rfl
    cases lane <;> refine bind_done rfl (bind_done rfl (bind_done good rfl))

theorem Contract.loadXmm (pc : U64) (alignment : Insn.Alignment) (lane : Insn.Lane)
    (dst : Xmm) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.simdMove (.mov alignment lane .legacy (xmmIndex dst) (.mem d.address))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (valid : d.valid)
    (aligned : alignmentOk (d.pointer s (pc + BitVec.ofNat 64 bs.length)) alignment)
    (readable : permits s.kernel Access.readable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) 16) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    Reaches s {xmm := [dst]} (· = {s with
      xmmRegisters := fun i => if i = dst then readLittleEndian s.memory p 16 else s.xmmRegisters i
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  intro p
  refine oneXmm location fetched decoded low ?_
  intro X a v m f j saved env o rst r ord now Q k
  have ptr := Displacement.effective (env := env.env) m valid r (congrArg Visible.toIntRegs now)
  have room := m.word (k := .read) readable
  have bound := readLow m.toFlat readable
  refine .bind (.done (sseEnabled ord) (.bind (.done (alignedMove ord (d.flat r) ptr lane.size aligned) ?_)))
  refine .bind (.bind (.done rfl (.bind (.done ptr ?_))))
  refine .load128 (by cases alignment <;> simp [moveKind]) o.user rst ord room bound
    (Names.flat (d.flat r) ⟨bound,by decide⟩) ?_
  exact writeLanes128 lane.size k

theorem Contract.storeXmm (pc : U64) (alignment : Insn.Alignment) (lane : Insn.Lane)
    (src : Xmm) (d : Displacement) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.simdMove (.movStore alignment lane .legacy d.address (xmmIndex src))))
    (low : pc.toNat + bs.length ≤ 2 ^ 47) (valid : d.valid)
    (aligned : alignmentOk (d.pointer s (pc + BitVec.ofNat 64 bs.length)) alignment)
    (writable : permits s.kernel Access.writable (d.pointer s (pc + BitVec.ofNat 64 bs.length)) 16) :
    let p := d.pointer s (pc + BitVec.ofNat 64 bs.length)
    Reaches s {memory := [Rivet.Internal.Region.written p 16]} (· = {s with
      memory := s.memory.storeBytes p 16 (littleEndianAt (s.xmmRegisters src) p)
      status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  intro p
  constructor
  · intro X a v m
    let loc := v.kernel.space.loc .write p.toNat 16
    let R : Continue := fun b w => b = a ∧ ∃ mem, Outside loc v.mem mem ∧ w = {v with mem}
    refine .retry R (Running X s {memory := [Rivet.Internal.Region.written p 16]} _)
      ⟨rfl,v.mem,fun _ _ => rfl,rfl⟩ ?_ (fun _ _ h => .done h)
    rintro σ plan x endAt next _ good again b _ ⟨rfl,mem,out,rfl⟩
    have orig := m.fetch location fetched decoded low
    have room := m.toFlat.bytes (k:=.write) writable
    have len : (stream s.memory p 16).length = 16 := by simp [stream,readSlice]
    have writes : X.footprint.Writes loc := by unfold loc; rw [← len]; exact room.writes
    have code : PointsTo v.kernel.space X.footprint mem .execute b.rip.toNat bs :=
      orig.code.congr (fun _ u _ _ ok => out u (fun h => (good u ok).2 (writes u h)))
    refine .compute (insn := .simdMove (.movStore alignment lane .legacy d.address (xmmIndex src)))
      (next := pc + BitVec.ofNat 64 bs.length) ⟨code,orig.low,orig.decodes,orig.next,orig.inSubset⟩ ?_
    intro f j saved env o initial _ retry r ord now
    have regsv := congrArg Visible.toIntRegs now
    have vec : r.vec = b.vec := congrArg Visible.vec now
    have ptr := Displacement.effective (env := env.env) m valid r regsv
    have bound := writeLow m.toFlat 16 writable
    obtain ⟨old,held,size⟩ := refresh room mem
    have restart : ∀ mem', Outside loc mem mem' → env.Restarts ⟨saved,mem',false⟩ :=
      fun mem' h => retry saved.flags mem' (again _ _ ⟨by rw [← initial]; rfl,mem',fun i ni => (h i ni).trans (out i ni),rfl⟩)
    refine .bind (.done (sseEnabled ord) (.bind (.done (alignedMove ord (d.flat r) ptr lane.size aligned)
      (.bind (.done rfl ?_)))))
    refine .bind (.done rfl (.bind (.done rfl (.bind (.done ptr ?_)))))
    refine .store128 (by cases alignment <;> simp [moveKind]) o.user ord m.apart held (size.trans len)
      bound (Names.flat (d.flat r) ⟨bound,by decide⟩) restart ?_
    refine ⟨rfl,intRegs r.user,r.vec,rfl,?_⟩
    have store : mem.write (loc.place (s.xmmRegisters src)) =
        v.kernel.space.store v.mem p.toNat (Bits.toBytes (s.xmmRegisters src)) := by
      rw [out.finish (Loc.place_loc loc _),AddressSpace.store,length_toBytes]
      have length : loc.length = 16 := by
        have hh := congrArg List.length room.values
        rw [List.length_map,len] at hh
        exact hh
      have zip : loc.place (s.xmmRegisters src) = loc.zip (Bits.toBytes (s.xmmRegisters src)) := by
        apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,length]
      exact congrArg v.mem.write zip
    change intRegs r.user = _ at regsv
    dsimp only [InstrState.write]
    rw [regsv,vec]
    change plan.After x _ {v with mem := mem.write (loc.place (Bits.zext 128 (b.vec.get (xmmIndex src))))}
    rw [m.xmm,store]
    apply next
    have ok := m.toFlat.write (by decide) writable (s.xmmRegisters src)
    have kept := writeKept 16 writable (s.xmmRegisters src)
    exact ⟨{s with memory := s.memory.storeBytes p 16 (littleEndianAt (s.xmmRegisters src) p), status := .running (pc + BitVec.ofNat 64 bs.length)},⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩,
      ⟨kept.1,kept.2,kept.3,kept.4,kept.5,kept.6⟩,rfl⟩
  · intro code stop
    rw [location] at stop
    contradiction

end Rivet.Internal
