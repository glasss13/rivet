module
public import Rivet.Laws.Instructions
public import Rivet.Machine.String

@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem forwardPointer {r : Regs} {e op w g k} (df : r.flags.df = false) :
    Insn.StringInstr.pointer ⟨op,w,.b64⟩ g k e r =
      .ret (r.gpr.get g + BitVec.ofNat 64 (k * w.bytes),r) := by
  refine bind_done rfl (bind_done rfl ?_)
  simp [df,Insn.negateIf,Bits.zext,Bits.ofNat]
  rfl

attribute [local irreducible] WpEnv.Runs WpEnv.Wp

theorem computes_stos {env : WpEnv} {a : IntRegs} {x : InstrState} {sp : U64}
    (plain : Plain x.saved.user) (restarts : env.Restarts x)
    (df : a.flags.df = false) (ptr : a.gpr.get .rdi = sp)
    (w : Size) (low : sp.toNat + w.bytes ≤ 2 ^ 47)
    {old Q} (apart : env.space.Apart) (held : PointsTo env.space env.footprint x.mem .write sp.toNat old)
    (size : old.length = w.bytes)
    (k : Q (a.set .rdi (sp + BitVec.ofNat 64 w.bytes))
      (env.space.store x.mem sp.toNat (Bits.toBytes ((a.gpr.get .rax).setWidth w.bits)))) :
    env.Computes (.string ⟨.stos .once,w,.b64⟩) a x Q := by
  rintro r o rfl
  change r.gpr.get .rdi = sp at ptr
  subst sp
  have off {e op} : Insn.StringInstr.pointer ⟨op,w,.b64⟩ .rdi 0 e r =
      .ret (r.gpr.get .rdi,r) := by rw [forwardPointer df]; simp
  refine .bind (.done rfl (.bind (.bind (.batchOne (.bind (.done rfl (.bind (.bind (.done off ?_)))))))))
  refine .slot (by cases w <;> decide) o plain restarts held size low (Names.flat rfl) ?_
  refine .done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl (.lift ?_))))))))
  let loc := env.space.loc .write (r.gpr.get .rdi).toNat old.length
  let val : Bits w.bits := (r.gpr.get .rax).setWidth w.bits
  have length : loc.length = w.bytes := (List.length_map (f := x.mem.get) (as := loc)).symm.trans ((congrArg List.length held.values).trans size)
  have zip : loc.place val = loc.zip val.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, length, val, show w.bits / 8 = w.bytes by cases w <;> rfl]
  rw [AddressSpace.store, length_toBytes, show w.bits / 8 = w.bytes by cases w <;> rfl] at k
  conv at k => arg 2; rw [← size]; erw [← zip]
  refine .transferValue (uniqueLoc apart) permits_loc held.writes ?_
  have step {e op} : Insn.StringInstr.pointer ⟨op,w,.b64⟩ .rdi 1 e r =
      .ret (r.gpr.get .rdi + BitVec.ofNat 64 w.bytes,r) := by rw [forwardPointer df, Nat.one_mul]
  refine .done rfl (.bind (.bind (.done step ?_)))
  exact .done rfl (.done rfl ⟨rfl,_,rfl,k⟩)

theorem Contract.stos (pc : U64) (w : Width) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.string ⟨.stos .once,w.size,.b64⟩)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (writable : permits s.kernel Access.writable (s.registers .rdi) w.bytes) :
    let p := s.registers .rdi
    Reaches s {registers := [.rdi], memory := [Rivet.Internal.Region.written p w.bytes]}
      (· = { (s.writeMemory p w ((s.registers .rax).setWidth w.bits)).writeRegister .rdi
        (p + BitVec.ofNat 64 w.bytes) with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p
  have kept := writeKept w.bytes writable ((s.registers .rax).setWidth w.bits)
  refine one location fetched decoded low ⟨?_, kept.2, kept.3, kept.4, kept.5, kept.6⟩ ?_
  · intro _ r ne
    simp at ne
    simp [MachineState.writeRegister,MachineState.writeMemory,ne]
  intro X a v m f j saved env o _ rst
  have room := m.toFlat.bytes (k := .write) writable
  have ok := m.toFlat.write (by cases w <;> decide) writable ((s.registers .rax).setWidth w.bits)
  refine computes_stos (a := {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length}) o.user rst m.forward (m.regs .rdi (by decide)) w.size
    (writeLow m.toFlat w.bytes writable (by cases w <;> decide)) m.apart room (by simp [stream,readSlice]) ?_
  erw [m.regs .rax (by decide)]
  exact ⟨⟨ok.apart, ok.low, ok.byte⟩, rfl, setReg m .rdi _ _ _, m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩


open Insn
abbrev copyOne (w : Size) : StringInstr := ⟨.movs .ds .once,w,.b64⟩

theorem copyElements {s : WpEnv} {x : InstrState} {r : Regs} {w : Size} {src dst : Loc}
    {v : Bits w.bits} {Q : Nat → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (df : r.flags.df = false)
    (fromLow : (r.gpr.get .rsi).toNat + 1 ≤ 2^47) (toLow : (r.gpr.get .rdi).toNat + 1 ≤ 2^47)
    (left : s.Probe x (src,r) ((copyOne w).copySource .ds 0 s.env r) false)
    (right : s.Probe x (dst,r) ((copyOne w).target .write 0 s.env r) false)
    (permit : s.space.Permits .read src) (stable : ∀ a ∈ src, s.footprint.stable a)
    (reads : x.mem.read w.bits src = v)
    (unique : dst.Nodup) (write : s.space.Permits .write dst) (owned : s.footprint.Writes dst)
    (k : Q 1 r (x.write (dst.place v))) :
    s.Runs ((copyOne w).elements ⟨0,.inOrder,false⟩) r x Q := by
  have off {g} : (copyOne w).pointer g 0 s.env r = .ret (r.gpr.get g,r) := by
    rw [forwardPointer df]; simp
  have source : Span (r.gpr.get .rsi) 1 := ⟨fromLow,by decide⟩
  have target : Span (r.gpr.get .rdi) 1 := ⟨toLow,by decide⟩
  have noAlias : (copyOne w).aliased .ds 0 src s.env r = .ret (false,r) := by
    refine bind_done off (bind_done (o.linear (Names.flat rfl source) source) ?_)
    refine bind_done off (bind_done (o.linear (Names.flat rfl target) target) ?_)
    exact bind_done off (bind_done off rfl)
  refine .bind (.lift (.choice fun c => ?_))
  cases c
  · refine .bind (.batchOne (.bind (.locateBoth left right (.bind (.done noAlias (.done rfl ?_))))))
    refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl (.lift ?_)))))))
    refine .transferMemory permit stable unique write owned ?_
    rw [reads]
    exact .done rfl k
  · have from_ : ∀ {P}, P src r x → s.Runs ((copyOne w).copySource .ds 0) r x P := by
      intro P h
      have p := left.wp (Q := fun z => P z.1 z.2) h
      rw [Bool.or_false] at p
      unfold WpEnv.Runs; exact p
    have to_ : ∀ {P}, P dst r x → s.Runs ((copyOne w).target .write 0) r x P := by
      intro P h
      have p := right.wp (Q := fun z => P z.1 z.2) h
      rw [Bool.or_false] at p
      unfold WpEnv.Runs; exact p
    refine .bind (.bind (.batchOne (.bind (from_ (.bind (.done rfl (.bind (.bind (.done rfl (.lift (.readAll permit stable ?_)))))))))))
    rw [reads]
    refine .done rfl (.bind (.batchOne (to_ (.done rfl ?_))))
    refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl (.lift ?_)))))))
    simp only [List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,bne_self_eq_false,
      Bool.or_self,Bool.and_false,Bool.false_eq_true,ite_false]
    refine .transferValue (v := v) unique write owned ?_
    exact .done rfl k

theorem computes_movs {s : WpEnv} {a : IntRegs} {x : InstrState} {p q : U64}
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (df : a.flags.df = false) (src : a.gpr.get .rsi = p) (dst : a.gpr.get .rdi = q)
    (w : Size) (fromLow : p.toNat + w.bytes ≤ 2 ^ 47) (toLow : q.toNat + w.bytes ≤ 2 ^ 47)
    {old Q} {v : Bits w.bits} (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (room : PointsTo s.space s.footprint x.mem .write q.toNat old)
    (size : old.length = w.bytes)
    (k : Q ((a.set .rsi (p + BitVec.ofNat 64 w.bytes)).set .rdi (q + BitVec.ofNat 64 w.bytes))
      (s.space.store x.mem q.toNat v.toBytes)) :
    s.Computes (.string (copyOne w)) a x Q := by
  rintro r o rfl
  change r.gpr.get .rdi = q at dst
  change r.gpr.get .rsi = p at src
  subst p q
  have small : 0 < w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have bytes : v.toBytes.length = w.bytes := by rw [length_toBytes]; cases w <;> rfl
  let fromLoc := s.space.loc .read (r.gpr.get .rsi).toNat w.bytes
  let toLoc := s.space.loc .write (r.gpr.get .rdi).toNat w.bytes
  have off {g} : (copyOne w).pointer g 0 s.env r = .ret (r.gpr.get g,r) := by
    rw [forwardPointer df]; simp
  have left : s.Probe x (fromLoc,r) ((copyOne w).copySource .ds 0 s.env r) false := by
    refine .copySource (.bindSem (a := r.gpr.get .rsi) (r' := r) ?_ ?_)
    · rw [off]; exact ⟨rfl,rfl⟩
    · simpa [Bits.zext] using Probe.locate (seg := .ds) small o plain restarts held bytes fromLow rfl
  have right : s.Probe x (toLoc,r) ((copyOne w).target .write 0 s.env r) false := by
    refine .bindSem (a := r.gpr.get .rdi) (r' := r) ?_ ?_
    · rw [off]; exact ⟨rfl,rfl⟩
    · simpa [Bits.zext] using Probe.locate (seg := .es) small o plain restarts room size toLow rfl
  have reads : x.mem.read w.bits fromLoc = v := by
    unfold fromLoc Contents.read
    have h := held.values
    rw [bytes] at h
    rw [h]
    have ofBytes {n m} (h : n = 8*m) (v : Bits n) : Bits.ofBytes n v.toBytes = v := by
      subst n; exact ofBytes_toBytes v
    exact ofBytes (m := w.bytes) (by cases w <;> rfl) v
  have writes := room.writes
  rw [size] at writes
  have length : toLoc.length = w.bytes := by
    have h := congrArg List.length room.values
    rw [List.length_map,size] at h
    exact h
  have zip : toLoc.place v = toLoc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,length,show w.bits / 8 = w.bytes by cases w <;> rfl]
  rw [AddressSpace.store,bytes,← zip] at k
  refine .bind (.done rfl (.bind (copyElements o df (by omega) (by omega) left right permits_loc ?_
    reads (uniqueLoc apart) permits_loc writes ?_)))
  · intro b hb
    exact held.allows (by rw [bytes]; exact hb)
  have step {t : Regs} {g} (h : t.flags.df = false) : (copyOne w).pointer g 1 s.env t =
      .ret (t.gpr.get g + BitVec.ofNat 64 w.bytes,t) := by rw [forwardPointer h,Nat.one_mul]
  refine .bind (.bind (.done (step df) (.done rfl (.bind (.bind (.done (step (t := _) df) ?_))))))
  exact .done rfl (.done rfl ⟨rfl,_,rfl,k⟩)

theorem Contract.movs (pc : U64) (w : Width) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.string (copyOne w.size))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (readable : permits s.kernel Access.readable (s.registers .rsi) w.bytes)
    (writable : permits s.kernel Access.writable (s.registers .rdi) w.bytes) :
    let p := s.registers .rsi
    let q := s.registers .rdi
    Reaches s {registers := [.rsi,.rdi], memory := [Rivet.Internal.Region.written q w.bytes]}
      (· = { ((s.writeMemory q w (readLittleEndian s.memory p w.bytes)).writeRegister .rsi
        (p + BitVec.ofNat 64 w.bytes)).writeRegister .rdi (q + BitVec.ofNat 64 w.bytes)
        with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro p q
  have kept := writeKept w.bytes writable (readLittleEndian s.memory p w.bytes)
  refine one location fetched decoded low ⟨?_,kept.2,kept.3,kept.4,kept.5,kept.6⟩ ?_
  · intro _ r ne
    simp at ne
    simp [MachineState.writeRegister,MachineState.writeMemory,ne]
  intro X a v m f j saved env o _ rst
  have small : 0 < w.bytes ∧ w.bytes ≤ 16 := by cases w <;> decide
  have held := m.toFlat.word (k := .read) readable small.2
  have room := m.toFlat.bytes (k := .write) writable
  have fromLow := readLow m.toFlat readable small
  have toLow := writeLow m.toFlat w.bytes writable small
  have ok := m.toFlat.write (n := 8 * w.bytes) (by omega) (by simpa using writable) (readLittleEndian s.memory p w.bytes)
  cases w
  all_goals
    refine computes_movs (a := {a.toIntRegs with rip := pc + BitVec.ofNat 64 bs.length}) o.user rst
      m.forward (m.regs .rsi (by decide)) (m.regs .rdi (by decide)) _ fromLow toLow m.apart held room
      (by simp [stream,readSlice]) ?_
    refine ⟨⟨ok.apart,ok.low,ok.byte⟩,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩
    intro g ne
    change (((a.gpr.set (reg .rsi) _).set (reg .rdi) _).get (reg g)) = _
    simp only [MachineState.writeRegister,MachineState.writeMemory,Table.get_set',distinct,m.regs _ ne]
    rfl

def repeated (copy : Bool) (w : Size) : StringInstr :=
  ⟨if copy then .movs .ds .counted else .stos .counted,w,.b64⟩

theorem Contract.emptyString (pc : U64) (copy : Bool) (w : Size) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.string (repeated copy w))) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (empty : s.registers .rcx = 0#64) :
    Reaches s {} (· = {s with status := .running (pc + BitVec.ofNat 64 bs.length)}) := by
  refine one location fetched decoded low ?_ ?_
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro X a v m f j saved env o _ rst r ord eq
  have left : r.gpr.get .rcx = 0#64 := by
    change (intRegs r.user).gpr.get (reg .rcx) = _
    rw [eq]
    exact (m.regs .rcx (by decide)).trans empty
  have count : (repeated copy w).remaining env.env r = .ret (0,r) := by
    refine bind_done rfl ?_
    simp [repeated,Bits.zext,left]
    rfl
  have done : (Instr.string (repeated copy w)).dispatch env.env r = .ret ((),r) := by
    cases copy <;> exact bind_done rfl (bind_done rfl (bind_done count rfl))
  refine .done done ⟨rfl,intRegs r.user,rfl,?_⟩
  rw [eq]
  exact ⟨⟨m.apart,m.low,m.byte⟩,rfl,m.regs,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,m.system,m.forward⟩

end Rivet.Internal
