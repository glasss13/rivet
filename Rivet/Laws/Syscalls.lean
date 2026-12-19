module
public import Rivet.Laws.Block
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem Contract.sysExitGroup (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 231#64) (allowed : s.kernel.passes .exit_group) :
    Reaches s {} (· = {s with status := .exited ((s.registers .rdi).setWidth 8)}) := by
  constructor
  · intro X a v m
    refine .step (fun _ _ => False) ?_ (by simp)
    intro σ p x endAt k stop
    refine .call (m.fetch location fetched decoded low) ?_
    intro u rcx r11 plain idle entry
    have gpr := congrArg (fun z : Visible => z.gpr) entry
    change u.gpr = _ at gpr
    apply exitGroup_wp idle (m.system.passes _ allowed) (by rw [gpr]; exact (m.regs .rax (by decide)).trans number)
    apply stop
    rw [gpr]
    change Exited _ _ _ _ _ (.exited ((a.gpr.get (reg .rdi)).slice 0 8))
    rw [m.regs .rdi (by decide)]
    exact ⟨{s with status := .exited ((s.registers .rdi).setWidth 8)},_,rfl,rfl,m.files,⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩,rfl⟩
  · intro code e
    simp [location] at e

theorem Contract.sysWrite (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 1#64) (fd : s.registers .rdi = 1#64)
    (allowed : s.kernel.passes .write) (openFd : s.kernel.inherited 1)
    (nonzero : (s.registers .rdx).toNat ≠ 0)
    (user : (s.registers .rsi).toNat ≤ taskSize)
    (readable : permits s.kernel Access.readable (s.registers .rsi) (s.registers .rdx).toNat) :
    let data := readSlice s.memory (s.registers .rsi) (s.registers .rdx).toNat
    Reaches s {registers := [.rax,.rcx,.r11], files := true} (fun t =>
      ∃ rcx r11 r, (isErrno r = true ∨ (0 < r.toNat ∧ r.toNat ≤ (s.registers .rdx).toNat)) ∧
        t = { ((s.writeRegister .rax r).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := s.files.put 1#32 (if !isErrno r then data.take r.toNat else [])
          status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro data
  constructor
  · intro X a v m
    refine .step (Running X _ _ _) ?_ (fun _ _ => .done)
    intro σ p x endAt k stop
    refine .call (m.fetch location fetched decoded low) ?_
    intro u rcx r11 plain idle entry
    have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
    have args : Transfer a.gpr 1#64 1#64 (s.registers .rsi) (s.registers .rdx) :=
      ⟨(m.regs .rax (by decide)).trans number, by
        rw [show a.gpr.get .rdi = 1#64 from (m.regs .rdi (by decide)).trans fd]; rfl,
        m.regs .rsi (by decide), m.regs .rdx (by decide), user⟩
    let bytes := stream s.memory (s.registers .rsi) (s.registers .rdx).toNat
    have size : (s.registers .rdx).toNat = bytes.length := by simp [bytes, stream, readSlice]
    have due : transfers writeCalls 1#64
        (.syscall .write [.value 1#64, .input bytes, .value (s.registers .rdx)] false) = true := by
      change (true && bytes.length != 0) = true
      simp [← size,nonzero]
    refine write_wp (fd := 1#64) (start := s.registers .rsi) (count := s.registers .rdx)
      (m.system.passes _ allowed) (m.system.inherited _ openFd).2 (by rw [gpr]; exact args.entered rcx r11) idle
      (m.system.inherited _ openFd).1 (m.bytes (k := .read) readable) size
      ⟨trivial, fun _ _ => ⟨due,.inr due⟩, fun _ _ _ =>
        ⟨⟨1#64, [], none⟩, ⟨rfl,.inr (by change 1 ≤ bytes.length; omega)⟩, _,rfl,by decide,rfl⟩, ?_⟩
    rintro reply sent ⟨_,_,_,_,nz,quiet⟩
    refine ⟨trivial, fun _ raised => (nomatch quiet.symm.trans raised), ?_⟩
    intro pending idle'
    let r := reply.result
    let t := { ((s.writeRegister .rax r).writeRegister .rcx rcx).writeRegister .r11 r11 with
      files := s.files.put 1#32 (if !isErrno r then data.take r.toNat else [])
      status := .running (pc + BitVec.ofNat 64 bs.length) }
    suffices h : p.After x (visible (returned u r)) (holding (v.answered 0
        (.syscall .write [.value 1#64,.input bytes,.value (s.registers .rdx)] false) reply) pending) by
      obtain ⟨y,step,there⟩ := h
      exact fun _ => .inl ⟨y,step,{plain with},idle',there⟩
    apply k
    refine ⟨t,?_,?_,rcx,r11,r,?_,rfl⟩
    · have vis : visible (returned u r) =
          {visible u with toIntRegs := (visible u).set .rax r} := rfl
      rw [vis,entry]
      refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,?_,{m.system with}⟩
      · intro g ne
        cases g <;> first | rfl | contradiction | exact m.regs _ ne
      · change s.files.put _ _ = _
        simp only [holding,View.answered,View.asked,View.note,List.foldl_append,List.foldl_cons,
          List.foldl_nil,updateFiles,taken_write,m.files]
        rw [show bytesWritten 1#64 (.request 0 (.syscall .write [.value 1#64, .input bytes, .value (s.registers .rdx)] false)) = [] from rfl, List.map_nil, FileSystem.put_nil]
        dsimp only [r]
        split
        · rw [← List.map_take, List.map_map]
          rw [show (BitVec.toFin ∘ fun b : Fin 256 => (BitVec.ofFin b : BitVec 8)) = id from rfl, List.map_id]
        · rfl
    · refine ⟨?_,fun _ _ _ => rfl, fun _ _ _ => rfl,fun _ _ => rfl,nofun,rfl⟩
      intro _ g ne
      simp at ne
      simp [t, MachineState.writeRegister,ne]
    · rcases sent.most with bad|bound
      · exact .inl bad
      exact .inr ⟨Nat.pos_of_ne_zero (fun z => nz (BitVec.eq_of_toNat_eq z)),size.symm ▸ bound⟩
  · intro code e
    simp [location] at e


theorem Contract.setFS (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 158#64) (code : s.registers .rdi = 0x1002#64)
    (allowed : s.kernel.passes .arch_prctl) (user : (s.registers .rsi).toNat < taskSize) :
    Reaches s {registers := [.rax,.rcx,.r11,.fsBase]} (fun t => ∃ rcx r11,
      t = { (((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11).writeRegister
        .fsBase (s.registers .rsi) with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  constructor
  · intro X a v m
    refine .step (Running X _ _ _) ?_ (fun _ _ => .done)
    intro σ p x endAt k stop
    refine .call (m.fetch location fetched decoded low) ?_
    intro u rcx r11 plain idle entry
    have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
    have num : u.gpr.get .rax = 158#64 := by rw [gpr]; exact (m.regs .rax (by decide)).trans number
    have op : u.gpr.get .rdi = 0x1002#64 := by rw [gpr]; exact (m.regs .rdi (by decide)).trans code
    have base : u.gpr.get .rsi = s.registers .rsi := by rw [gpr]; exact m.regs .rsi (by decide)
    refine systemCall_wp num (m.system.passes _ allowed) rfl ?_
    rw [dispatch,callNumber,num]
    change KernelProgWp _ _ _ _ _ _ (archPrctl 0 u ((u.gpr.get .rdi).field 0 32) (u.gpr.get .rsi)) _ _
    rw [op,base,archPrctl,ite_eq_left (by decide)]
    have demand : demandUserAddress (s.registers .rsi) = pure () := by
      unfold demandUserAddress
      rw [show (Bits.toNat (s.registers .rsi) <ᵇ taskSize) = true from X86.ltb_iff.mpr user]; rfl
    rw [demand]
    refine finish_wp (S := p.scope) (pins := []) (u := {u with fs.base := s.registers .rsi}) (result := 0#64) idle rfl ?_
    let u' := returned {u with fs.base := s.registers .rsi} 0#64
    suffices h : p.After x (visible u') v by
      obtain ⟨y,step,there⟩ := h
      exact fun _ => .inl ⟨y,step,⟨plain.code,plain.noStep,plain.noAlignment,plain.keys,
        plain.data,user⟩,idle,there⟩
    apply k
    let t := { (((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11).writeRegister
        .fsBase (s.registers .rsi) with status := .running (pc + BitVec.ofNat 64 bs.length) }
    refine ⟨t,?_,?_,rcx,r11,rfl⟩
    · have vis : visible u' =
          {visible u with fsBase := s.registers .rsi, toIntRegs := (visible u).set .rax 0#64} := rfl
      rw [vis,entry]
      refine ⟨⟨m.apart,m.low,m.byte⟩,rfl,?_,m.zf,m.cf,m.sf,m.ov,rfl,m.xmm,m.files,m.system⟩
      intro g ne
      cases g <;> first | rfl | contradiction | exact m.regs _ ne
    · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
      intro _ g ne
      simp at ne
      simp [t,MachineState.writeRegister,ne]
  · intro code e
    simp [location] at e
end Rivet.Internal
