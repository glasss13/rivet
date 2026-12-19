module
public import Rivet.Machine.Mapping
import all Rivet.Machine.Memory
public import Rivet.Laws.Instructions
public import Rivet.Machine.Read
public import Rivet.Machine.Time
public import Rivet.Machine.Descriptor
@[expose] public section
namespace Rivet.Internal
open X86 X86.User X86.User.Linux X86.User.WpEnv
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem _root_.Rivet.Syscall.prove {pc : U64} {s : MachineState} {bs : List Byte}
    {c : Changes} {P : MachineState → Prop}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2^47)
    (proof : ∀ {X a v}, Matches X s a v → ∀ {σ} (p : Program σ) x endAt,
      (∀ b w, Running X s c P b w → p.After x b w) →
      (∀ t e, Exited X s c P t e → endAt t e) →
      ∀ u rcx r11, Plain u → v.kernel.Plain 0 →
      visible u = { a with toIntRegs := { (a.set .rcx rcx).set .r11 r11 with
        rip := pc + BitVec.ofNat 64 bs.length } } →
      KernelProgWp X.footprint p.scope.linux (outputWorld X.initial) (spec endAt) 0
        ((p.plan 0).After x false) (syscall .any p.scope 0 u) [] v) :
    Reaches s c P := by
  constructor
  · intro X a v m
    refine .step (Running X _ _ _) ?_ (fun _ _ => .done)
    intro σ p x endAt k stop
    exact .call (m.fetch location fetched decoded low) (proof m p x endAt k stop)
  · intro code stopped
    simp [location] at stopped

theorem _root_.Rivet.Syscall.exit_group (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 231#64) :
    Reaches s {} (· = {s with status := .exited ((s.registers .rdi).setWidth 8)}) := by
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr := congrArg (fun z : Visible => z.gpr) entry
  change u.gpr = _ at gpr
  refine exitGroup_wp idle (m.system.passes _) (by rw [gpr]; exact (m.regs .rax (by decide)).trans number)
    (fun _ => trivial) ?_
  intro n
  have files : s.files = (withNotice 0 v.trace n).foldl updateFiles X.initial := by
    cases n
    · exact m.files
    · simp [withNotice,List.foldl_append,updateFiles,m.files]
  apply stop
  rw [gpr]
  change Exited _ _ _ _ _ (.exited ((a.gpr.get (reg .rdi)).slice 0 8))
  rw [m.regs .rdi (by decide)]
  exact ⟨{s with status := .exited ((s.registers .rdi).setWidth 8)},_,rfl,rfl,files,⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl⟩,rfl⟩

private theorem intArg {w x : U64} (h : w = x) :
    (Param.int.truncate w).setWidth 32 = x.setWidth 32 := by
  simp [h,Param.truncate,Bits.zext]

private theorem descriptorReturn {X : Context} {s : MachineState} {a : Visible} {v : V} {u : UserRegs}
    {P : MachineState → Prop} {changed : Bool} {pc rcx r11 : U64} {q : Request} {reply : q.Reply}
    (m : Matches X s a v)
    (entry : visible u = { a with toIntRegs := { (a.set .rcx rcx).set .r11 r11 with rip := pc } })
    (r : U64) (fs : FileSystem)
    (files : fs = updateFiles s.files (.reply 0 q reply)) (kept : changed = false → fs = s.files)
    (post : P { ((s.writeRegister .rax r).writeRegister .rcx rcx).writeRegister .r11 r11 with
      files := fs, status := .running pc }) :
    Running X s { registers := [.rax,.rcx,.r11], files := changed } P
      (visible (returned u r)) (v.answered 0 q reply) := by
  refine ⟨_,?_,?_,post⟩
  · have vis : visible (returned u r) =
        {visible u with toIntRegs := (visible u).set .rax r} := rfl
    rw [vis,entry]
    refine ⟨m.flat,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,?_,m.system,m.forward⟩
    · intro g ne
      cases g <;> first | rfl | contradiction | exact m.regs _ ne
    · change fs = _
      rw [files,m.files]
      simp only [View.answered,View.asked,View.note,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ => kept,rfl⟩
    intro _ g ne
    simp at ne
    simp [MachineState.writeRegister,ne]

theorem _root_.Rivet.Syscall.fadvise64 (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 221#64) :
    let fd := (s.registers .rdi).setWidth 32
    Reaches s { registers := [.rax, .rcx, .r11] } (fun final =>
      (∃ rcx r11, (s.files.descriptors fd ≠ none ∧ 0 ≤ (s.registers .rdx).toInt ∧
          (s.registers .r10).setWidth 32 ≤ 5#32) ∧
        final = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (pc + BitVec.ofNat 64 bs.length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (s.files.descriptors fd = none → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (pc + BitVec.ofNat 64 bs.length) })) := by
  intro fd
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have num : u.gpr.get .rax = 221#64 := by rw [gpr]; exact (m.regs .rax (by decide)).trans number
  have descriptor : (Param.int.truncate (u.gpr.get .rdi)).setWidth 32 = fd := by
    rw [gpr]
    exact intArg (m.regs .rdi (by decide))
  have arg : u.gpr.get .rdx = s.registers .rdx := by rw [gpr]; exact m.regs .rdx (by decide)
  have last : (Param.int.truncate (u.gpr.get .r10)).setWidth 32 = (s.registers .r10).setWidth 32 := by
    rw [gpr]
    exact intArg (m.regs .r10 (by decide))
  refine advise_wp (m.system.passes _) (m.system.inherited _) num idle trivial (fun _ _ => ⟨rfl,.inr rfl⟩) ?_ ?_
  · intro fs _
    exact ⟨_,rfl,rfl,.inr ⟨by decide,fun _ => rfl⟩⟩
  rintro reply fs _ path ⟨_,answer⟩
  have same := fileState path
  simp only [View.asked,View.note,List.foldl_append,List.foldl_cons,List.foldl_nil,updateFiles] at same
  have prior : fs = s.files := same.trans m.files.symm
  rw [prior] at answer
  change reply.signal = none ∧ adviseReply s.files ((Param.int.truncate (u.gpr.get .rdi)).setWidth 32)
    (u.gpr.get .rdx) ((Param.int.truncate (u.gpr.get .r10)).setWidth 32) reply.result at answer
  rw [descriptor,arg,last] at answer
  obtain ⟨quiet,result⟩ := answer
  refine ⟨trivial,quiet,?_⟩
  let r := reply.result
  suffices h : p.After x (visible (returned u r)) (v.answered 0 (adviseRequest u) reply) by
    obtain ⟨y,step,there⟩ := h
    exact fun _ => .inl ⟨y,step,{plain with},idle,there⟩
  apply k
  refine descriptorReturn m entry r s.files rfl (fun _ => rfl) ?_
  rcases result with ⟨ok,valid⟩ | error
  · refine .inl ⟨rcx,r11,valid,?_⟩
    rw [show r = 0#64 from ok]
    rfl
  · exact .inr ⟨rcx,r11,r,error,rfl⟩

theorem _root_.Rivet.Syscall.lseek (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 8#64) :
    let fd := (s.registers .rdi).setWidth 32
    Reaches s { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 position,
        s.files.seek fd (s.registers .rsi).toInt ((s.registers .rdx).setWidth 32) =
          some position ∧
        final = { ((s.writeRegister .rax (BitVec.ofNat 64 position)).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := s.files.setPosition fd position
          status := .running (pc + BitVec.ofNat 64 bs.length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          ((s.files.descriptors fd).isSome = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (pc + BitVec.ofNat 64 bs.length) })) := by
  intro fd
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have num : u.gpr.get .rax = 8#64 := by rw [gpr]; exact (m.regs .rax (by decide)).trans number
  have descriptor : (Param.int.truncate (u.gpr.get .rdi)).setWidth 32 = fd := by
    rw [gpr]
    exact intArg (m.regs .rdi (by decide))
  have arg : u.gpr.get .rsi = s.registers .rsi := by rw [gpr]; exact m.regs .rsi (by decide)
  have last : (Param.int.truncate (u.gpr.get .rdx)).setWidth 32 = (s.registers .rdx).setWidth 32 := by
    rw [gpr]
    exact intArg (m.regs .rdx (by decide))
  refine seek_wp (m.system.passes _) (m.system.inherited _) num idle trivial (fun _ _ => ⟨rfl,.inr rfl⟩) ?_ ?_
  · intro fs _
    exact ⟨_,rfl,rfl,.inr ⟨by decide,by decide,fun _ => rfl⟩⟩
  rintro reply fs _ path ⟨_,answer⟩
  have same := fileState path
  simp only [View.asked,View.note,List.foldl_append,List.foldl_cons,List.foldl_nil,updateFiles] at same
  have prior : fs = s.files := same.trans m.files.symm
  rw [prior] at answer
  change reply.signal = none ∧ seekReply s.files ((Param.int.truncate (u.gpr.get .rdi)).setWidth 32)
    (u.gpr.get .rsi) ((Param.int.truncate (u.gpr.get .rdx)).setWidth 32) reply.result at answer
  rw [descriptor,arg,last] at answer
  obtain ⟨quiet,result⟩ := answer
  refine ⟨trivial,quiet,?_⟩
  let r := reply.result
  suffices h : p.After x (visible (returned u r)) (v.answered 0 (seekRequest u) reply) by
    obtain ⟨y,step,there⟩ := h
    exact fun _ => .inl ⟨y,step,{plain with},idle,there⟩
  apply k
  refine descriptorReturn m entry r (if !isErrno r then s.files.setPosition fd r.toNat else s.files) ?_ nofun ?_
  · rw [← descriptor]
    rfl
  rcases result with ⟨ok,valid⟩ | ⟨bad,error⟩
  · refine .inl ⟨rcx,r11,r.toNat,valid,?_⟩
    simp only [r,ok,Bool.not_false,↓reduceIte,BitVec.ofNat_toNat]
    rfl
  · refine .inr ⟨rcx,r11,r,error,?_⟩
    simp only [r,bad,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rfl

theorem _root_.Rivet.Syscall.write (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 1#64)
    (readable : permits s.kernel Access.readable (s.registers .rsi) (s.registers .rdx).toNat)
    (ready : s.files.writeReady ((s.registers .rdi).setWidth 32) (s.registers .rdx).toNat)
    (user : 0 < (s.registers .rdx).toNat ∨ (s.registers .rsi).toNat ≤ taskSize) :
    let fd := (s.registers .rdi).setWidth 32
    let buffer := s.registers .rsi
    let count := s.registers .rdx
    Reaches s { registers := [.rax, .rcx, .r11], files := true } (fun final =>
      (∃ rcx r11 returned,
        (s.files.writable fd = true ∧ returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧
          (count = 0#64 ∨ returned ≠ 0#64) ∧ (s.files.isPipe fd = true → returned = count)) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          files := s.files.put fd (readSlice s.memory buffer returned.toNat)
          status := .running (pc + BitVec.ofNat 64 bs.length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (s.files.writable fd = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (pc + BitVec.ofNat 64 bs.length) })) := by
  intro fd buffer count
  let data := readSlice s.memory buffer count.toNat
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have lowBuffer : (s.registers .rsi).toNat ≤ taskSize := by
    rcases user with pos | low
    case inr => exact low
    exact Nat.le_of_lt (m.flat.low _ ((permits_iff.mp readable).2 _ (Nat.le_refl _) (by omega)))
  have args : Transfer a.gpr 1#64 (fd.setWidth 64) (s.registers .rsi) (s.registers .rdx) :=
    ⟨(m.regs .rax (by decide)).trans number, by
      change ((a.gpr.get (reg .rdi)).setWidth 32).setWidth 64 = _
      rw [m.regs .rdi (by decide)],
      m.regs .rsi (by decide), m.regs .rdx (by decide), lowBuffer⟩
  let bytes := stream s.memory (s.registers .rsi) (s.registers .rdx).toNat
  have size : (s.registers .rdx).toNat = bytes.length := by simp [bytes, stream, readSlice]
  refine write_wp (fd := fd.setWidth 64) (start := s.registers .rsi) (count := s.registers .rdx)
    (m.system.passes _) (m.system.inherited _) (by rw [gpr]; exact args.entered rcx r11) idle
    (m.flat.bytes (k := .read) readable) size
    trivial (fun _ _ => ⟨rfl,.inr rfl⟩) ?_ ?_
  · intro fs _
    refine ⟨_,rfl,?_⟩
    exact fun _ => ⟨rfl,.inr ⟨by decide,by decide,fun _ => rfl⟩⟩
  rintro reply fs _ path ⟨_,answer⟩
  have same := fileState path
  simp only [View.asked,View.note,List.foldl_append,List.foldl_cons,List.foldl_nil,
    writeRequest,updateFiles] at same
  have prior : fs = s.files := same.trans m.files.symm
  rw [prior] at answer
  change s.files.writeReady ((fd.setWidth 64).setWidth 32) count.toNat →
    reply.signal = none ∧ writeReply s.files ((fd.setWidth 64).setWidth 32) count reply.result at answer
  have truncate : (fd.setWidth 64).setWidth 32 = fd := by bv_omega
  rw [truncate] at answer
  obtain ⟨quiet,result⟩ := answer ready
  refine ⟨trivial,quiet,?_⟩
  let r := reply.result
  suffices h : p.After x (visible (returned u r)) (v.answered 0
      (writeRequest (fd.setWidth 64) count bytes) reply) by
    obtain ⟨y,step,there⟩ := h
    exact fun _ => .inl ⟨y,step,{plain with},idle,there⟩
  apply k
  refine descriptorReturn m entry r (s.files.put fd (if !isErrno r then data.take r.toNat else [])) ?_ nofun ?_
  · simp only [writeRequest,updateFiles,truncate]
    dsimp only [r]
    split
    · rw [← List.map_take, List.map_map]
      rw [show (BitVec.toFin ∘ fun b : Fin 256 => (BitVec.ofFin b : BitVec 8)) = id from rfl, List.map_id]
    · rfl
  · rcases result with ⟨ok,written⟩ | ⟨bad,error⟩
    · refine .inl ⟨rcx,r11,r,written,?_⟩
      have le : r.toNat ≤ count.toNat := written.2.1
      simp only [data, r, ok, Bool.not_false, ↓reduceIte, readSlice, ← List.map_take,
        List.take_range, Nat.min_eq_left le]
    · refine .inr ⟨rcx,r11,r,error,?_⟩
      simp only [r, bad, Bool.not_true, Bool.false_eq_true, ↓reduceIte, FileSystem.put_nil]
      rfl

theorem _root_.Rivet.Syscall.clock_gettime (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 228#64)
    (clock : (s.registers .rdi).setWidth 32 ≤ 7#32)
    (writable : permits s.kernel Access.writable (s.registers .rsi) 16) :
    let time := s.registers .rsi
    Reaches s { registers := [.rax,.rcx,.r11], memory := [Rivet.Internal.Region.written time 16] } (fun final =>
      ∃ rcx r11 bytes, (readLittleEndian bytes (time + 8#64) 8).toNat < 1000000000 ∧
        final = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := s.memory.storeBytes time 16 bytes
          status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  intro time
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have nonzero : time ≠ 0#64 := by
    intro eq
    have ok := (permits_iff.mp writable).2 time (Nat.le_refl _) (by unfold time; omega)
    rw [eq,m.system.null] at ok
    contradiction
  have lowTime : time.toNat ≤ taskSize := by
    have ok := (permits_iff.mp writable).2 time (Nat.le_refl _) (by unfold time; omega)
    apply Nat.le_of_lt
    apply m.flat.low
    cases e : s.kernel.access time <;> simp [e,Access.writable,Access.readable] at ok ⊢
  let id := Param.int.truncate (u.gpr.get .rdi)
  refine time_wp (clock := id) (start := time) (m.system.passes _)
    (by rw [gpr]; exact (m.regs .rax (by decide)).trans number)
    (by rw [gpr]; change (a.gpr.get (reg .rdi)).setWidth 32 ≤ _; rwa [m.regs .rdi (by decide)])
    rfl (by rw [gpr]; exact m.regs .rsi (by decide)) nonzero lowTime idle m.system.active
    (m.flat.bytes (k := .write) writable) (by simp [stream,readSlice])
    trivial (fun _ _ => ⟨rfl,.inr rfl⟩) (fun _ _ => ⟨_,rfl,trivial⟩) ?_
  intro reply fs fs' path accepted data out result len bound
  refine ⟨trivial,?_⟩
  let bytes := bytesAt (data.map BitVec.toFin) time s.memory
  let t := { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
    memory := s.memory.storeBytes time 16 bytes
    status := .running (pc + BitVec.ofNat 64 bs.length) }
  let after := v.answered 0 (timeRequest id) reply
  suffices h : p.After x (visible (returned u 0#64))
      {after with mem := v.kernel.space.store v.mem time.toNat data} by
    obtain ⟨y,step,there⟩ := h
    exact fun _ => .inl ⟨y,step,{plain with},idle,there⟩
  have conv : (data.map BitVec.toFin).map BitVec.ofFin = data := by
    rw [List.map_map]
    exact List.map_id _
  apply k
  refine ⟨t,?_,?_,rcx,r11,bytes,?_,rfl⟩
  · have vis : visible (returned u 0#64) = {visible u with toIntRegs := (visible u).set .rax 0#64} := rfl
    rw [vis,entry]
    have updated := m.flat.receive writable (data.map BitVec.toFin) (by simp [len])
    rw [conv] at updated
    refine ⟨updated,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,?_,m.system,m.forward⟩
    · intro g ne
      cases g <;> first | rfl | contradiction | exact m.regs _ ne
    · simp only [t,after,View.answered,View.asked,View.note,List.foldl_append,List.foldl_cons,
        List.foldl_nil,timeRequest,updateFiles]
      exact m.files
  · have kept := storeKept 16 writable bytes
    refine ⟨?_,kept.2,kept.3,kept.4,fun _ _ => rfl,kept.6⟩
    intro _ g ne
    simp at ne
    simp [t,MachineState.writeRegister,ne]
  · have encoded := read_bytes bytes (time + 8#64) (n := 8) (by decide)
    have eq : stream bytes (time + 8#64) 8 = (data.drop 8).take 8 := by
      simp only [bytes,stream,readSlice_bytesAt (base := time) (address := time + 8#64) (size := 8) 8 rfl (by decide),List.length_map,len,
        List.drop_eq_nil_of_le (show (readSlice s.memory (time + 8#64) 8).length ≤ 16-8 by simp [readSlice]),List.append_nil,List.map_take,List.map_drop,conv]
    rw [eq] at encoded
    unfold u64At at bound
    rw [encoded,ofBytes_toBytes (n := 8)] at bound
    exact bound

theorem _root_.Rivet.Syscall.read (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 0#64)
    (writable : permits s.kernel Access.writable (s.registers .rsi) (s.registers .rdx).toNat)
    (ready : s.files.readReady ((s.registers .rdi).setWidth 32) (s.registers .rdx).toNat)
    (user : 0 < (s.registers .rdx).toNat ∨ (s.registers .rsi).toNat ≤ taskSize) :
    let fd := (s.registers .rdi).setWidth 32
    let buffer := s.registers .rsi
    let count := s.registers .rdx
    let unread := s.files.unread fd
    Reaches s { registers := [.rax,.rcx,.r11], memory := [Rivet.Internal.Region.written buffer count.toNat],
                files := true } (fun final =>
      (∃ rcx r11 returned,
        (s.files.readable fd = true ∧ returned ≤ count ∧ returned ≤ 0x7ffff000#64 ∧
          returned.toNat ≤ unread.length ∧ (count = 0#64 ∨ unread = [] ∨ returned ≠ 0#64)) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := s.memory.storeBytes buffer count.toNat (bytesAt (unread.take returned.toNat) buffer s.memory)
          files := s.files.consume fd returned.toNat
          status := .running (pc + BitVec.ofNat 64 bs.length) }) ∨
      (∃ rcx r11 returned, (syscallError returned = true ∧
          (s.files.readable fd = false → returned = 0xfffffffffffffff7#64)) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (pc + BitVec.ofNat 64 bs.length) })) := by
  intro fd buffer count unread
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have lowBuffer : buffer.toNat ≤ taskSize := by
    rcases user with pos | low
    case inr => exact low
    have ok := (permits_iff.mp writable).2 buffer (Nat.le_refl _) (by unfold buffer; omega)
    apply Nat.le_of_lt
    apply m.flat.low
    cases e : s.kernel.access buffer <;> simp [e,Access.writable,Access.readable] at ok ⊢
  have args : Transfer a.gpr 0#64 (fd.setWidth 64) buffer count :=
    ⟨(m.regs .rax (by decide)).trans number, by
      change ((a.gpr.get (reg .rdi)).setWidth 32).setWidth 64 = _
      rw [m.regs .rdi (by decide)],
      m.regs .rsi (by decide),m.regs .rdx (by decide),lowBuffer⟩
  refine read_wp (fd := fd.setWidth 64) (start := buffer) (count := count)
    (m.system.passes _) (m.system.inherited _) (by rw [gpr]; exact args.entered rcx r11) idle
    m.system.active (m.flat.bytes (k := .write) writable) (by simp [stream,readSlice,count])
    trivial (fun _ _ => ⟨rfl,.inr rfl⟩) ?_ ?_
  · intro fs _
    refine ⟨_,rfl,?_⟩
    exact fun _ => ⟨rfl,.inr ⟨by decide,by decide,fun _ => rfl,rfl⟩⟩
  rintro reply fs _ path ⟨_,answer⟩
  have same := fileState path
  simp only [View.asked,View.note,List.foldl_append,List.foldl_cons,List.foldl_nil,readRequest,
    updateFiles] at same
  have prior : fs = s.files := same.trans m.files.symm
  rw [prior] at answer
  change s.files.readReady ((fd.setWidth 64).setWidth 32) count.toNat →
    reply.signal = none ∧ readReply s.files ((fd.setWidth 64).setWidth 32) count reply at answer
  have truncate : (fd.setWidth 64).setWidth 32 = fd := by bv_omega
  rw [truncate] at answer
  obtain ⟨quiet,result⟩ := answer ready
  let r := reply.result
  let data := if !isErrno r then unread.take r.toNat else []
  have copied : reply.outputs = [data.map BitVec.ofFin] ∧ data.length ≤ count.toNat := by
    rcases result with ⟨ok,_,le,_,_,_,out⟩ | ⟨err,_,_,out⟩
    · have bound : r.toNat ≤ count.toNat := le
      simp only [data,r,ok,Bool.not_false,↓reduceIte]
      exact ⟨out, Nat.le_trans (List.length_take_le ..) bound⟩
    · simp [data,r,err,out]
  refine ⟨trivial,quiet,_,copied.1,by simpa using copied.2,?_⟩
  let t := { ((s.writeRegister .rax r).writeRegister .rcx rcx).writeRegister .r11 r11 with
    memory := s.memory.storeBytes buffer count.toNat (bytesAt data buffer s.memory)
    files := if !isErrno r then s.files.consume fd r.toNat else s.files
    status := .running (pc + BitVec.ofNat 64 bs.length) }
  let after := v.answered 0 (readRequest (fd.setWidth 64) count) reply
  suffices h : p.After x (visible (returned u r))
      {after with mem := v.kernel.space.store v.mem buffer.toNat (data.map BitVec.ofFin)} by
    obtain ⟨y,step,there⟩ := h
    exact fun _ => .inl ⟨y,step,{plain with},idle,there⟩
  apply k
  refine ⟨t,?_,?_,?_⟩
  · have vis : visible (returned u r) = {visible u with toIntRegs := (visible u).set .rax r} := rfl
    rw [vis,entry]
    have updated := m.flat.receive writable data copied.2
    refine ⟨updated,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,?_,m.system,m.forward⟩
    · intro g ne
      cases g <;> first | rfl | contradiction | exact m.regs _ ne
    · simp only [t,after,View.answered,View.asked,View.note,List.foldl_append,List.foldl_cons,
        List.foldl_nil,readRequest,updateFiles,m.files,truncate]
      rfl
  · have kept := storeKept count.toNat writable (bytesAt data buffer s.memory)
    refine ⟨?_,kept.2,kept.3,kept.4,nofun,kept.6⟩
    intro _ g ne
    simp at ne
    simp [t,MachineState.writeRegister,ne]
  · rcases result with ⟨ok,readable,le,cap,len,progress,_⟩ | ⟨err,bad,closed,_⟩
    · refine .inl ⟨rcx,r11,r,⟨readable,le,cap,len,progress⟩,?_⟩
      simp [t,data,r,ok]
    · refine .inr ⟨rcx,r11,r,⟨bad,closed⟩,?_⟩
      have unchanged : s.memory.storeBytes buffer count.toNat (bytesAt [] buffer s.memory) = s.memory := by
        funext q
        simp [Rivet.Memory.storeBytes,bytesAt]
      simp [t,data,r,err,unchanged,MachineState.writeRegister]

theorem _root_.Rivet.Syscall.arch_prctl (pc : BitVec 64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 158#64) (code : s.registers .rdi = 0x1002#64)
    (user : (s.registers .rsi).toNat < taskSize) :
    Reaches s {registers := [.rax,.rcx,.r11,.fsBase]} (fun t => ∃ rcx r11,
      t = { (((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11).writeRegister
        .fsBase (s.registers .rsi) with status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have num : u.gpr.get .rax = 158#64 := by rw [gpr]; exact (m.regs .rax (by decide)).trans number
  have op : u.gpr.get .rdi = 0x1002#64 := by rw [gpr]; exact (m.regs .rdi (by decide)).trans code
  have base : u.gpr.get .rsi = s.registers .rsi := by rw [gpr]; exact m.regs .rsi (by decide)
  refine systemCall_wp num (m.system.passes .arch_prctl) rfl ?_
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
    refine ⟨m.flat,rfl,?_,m.zf,m.cf,m.sf,m.ov,rfl,m.xmm,m.files,m.system,m.forward⟩
    intro g ne
    cases g <;> first | rfl | contradiction | exact m.regs _ ne
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ g ne
    simp at ne
    simp [t,MachineState.writeRegister,ne]

theorem _root_.Rivet.Syscall.set_tid_address (pc : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2^47)
    (number : s.registers .rax = 218#64) :
    Reaches s {registers := [.rax,.rcx,.r11]} (fun t => ∃ rcx r11,
      t = { ((s.writeRegister .rax s.kernel.tid).writeRegister .rcx rcx).writeRegister .r11 r11 with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have num : u.gpr.get .rax = 218#64 := by rw [gpr]; exact (m.regs .rax (by decide)).trans number
  let y := updateTask 0 (fun t => {t with clearChildTid := u.gpr.get .rdi}) v.kernel
  have h := idle.privateExit
  have tasks : y.tasks = [{v.kernel.task 0 with clearChildTid := u.gpr.get .rdi}] := by
    change List.map _ v.kernel.tasks = _
    rw [idle.own]
    simp [h.thread]
  have task : y.task 0 = {v.kernel.task 0 with clearChildTid := u.gpr.get .rdi} := by
    conv => lhs; unfold State.task
    rw [tasks]
    simp [h.thread]
  have private' : y.PrivateExit 0 := by
    refine ⟨h.alone,h.files,h.shared,h.cache,h.prompt,h.child,?_,?_⟩
    · rw [task]; exact h.robust
    · rw [task]; exact h.thread
  have idle' : y.Plain 0 := by
    refine ⟨by rw [tasks]; rfl,idle.alive,idle.going,private',?_,?_,?_,?_,idle.unwoken,idle.root,idle.unread⟩
    · rw [task]; exact idle.noSequences
    · rw [task]; exact idle.held
    · rw [tasks,task]
    · rw [task]; exact idle.uncut
  have system : System s.kernel y := by
    refine ⟨?_,m.system.pid,m.system.low,m.system.brk,?_,?_,m.system.active,m.system.seeds,m.system.faults,m.system.null⟩
    · rw [task]; exact m.system.tid
    · rw [task]; exact m.system.passes
    · intro n
      have old := m.system.inherited n
      exact ⟨old.1,old.2.1,old.2.2.1,idle'.single⟩
  refine systemCall_wp num (m.system.passes .set_tid_address) rfl ?_
  rw [dispatch,callNumber,num]
  refine change_wp (x := y) rfl ⟨rfl,fun _ => switchTo_alone private'.alone⟩ ?_
  refine finish_wp (v := {v with kernel := y}) idle' rfl ?_
  suffices h : p.After x (visible (returned u (v.kernel.task 0).tid)) {v with kernel := y} by
    obtain ⟨j,step,there⟩ := h
    exact fun _ => .inl ⟨j,step,{plain with},idle',there⟩
  rw [← m.system.tid]
  apply k
  refine ⟨_,?_,?_,rcx,r11,rfl⟩
  · have vis : visible (returned u s.kernel.tid) =
        {visible u with toIntRegs := (visible u).set .rax s.kernel.tid} := rfl
    rw [vis,entry]
    refine ⟨m.flat,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,system,m.forward⟩
    intro g ne
    cases g <;> first | rfl | contradiction | exact m.regs _ ne
  · refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
    intro _ g ne
    simp at ne
    simp [MachineState.writeRegister,ne]

theorem _root_.Rivet.Syscall.query {pc : U64} {s : MachineState} {bs : List Byte}
    {call : Sysno} {result : U64}
    (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2^47)
    (number : s.registers .rax = BitVec.ofNat 64 call.number)
    (fits : Bits.field (BitVec.ofNat 64 call.number) 0 32 = call.number)
    (ordinary : (call.number == Sysno.restart_syscall.number) = false)
    (answer : ∀ {S : Scope} {u : UserRegs} {v : V} {f : Footprint} {W : World interface FileSystem}
      {Q : UserRegs → V → Prop} {exit : Exit},
      System s.kernel v.kernel → u.gpr.get .rax = BitVec.ofNat 64 call.number →
      KernelProgWp f S.linux W (spec exit) 0 Q (syscallReturn 0 u result) []
        (v.note (.notice 0 (.answered call result))) →
      KernelProgWp f S.linux W (spec exit) 0 Q (dispatch .any S 0 u) [] v) :
    Reaches s {registers := [.rax,.rcx,.r11]} (fun t => ∃ rcx r11,
      t = { ((s.writeRegister .rax result).writeRegister .rcx rcx).writeRegister .r11 r11 with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have num : u.gpr.get .rax = BitVec.ofNat 64 call.number := by
    rw [gpr]; exact (m.regs .rax (by decide)).trans number
  refine systemCall_wp num (by rw [fits]; exact m.system.passes _)
    (by rw [fits]; exact ordinary) (answer m.system num ?_)
  refine finish_wp idle rfl ?_
  suffices h : p.After x (visible (returned u result)) (v.note (.notice 0 (.answered call result))) by
    obtain ⟨y,step,there⟩ := h
    exact fun _ => .inl ⟨y,step,{plain with},idle,there⟩
  apply k
  let t := { ((s.writeRegister .rax result).writeRegister .rcx rcx).writeRegister .r11 r11 with
    status := .running (pc + BitVec.ofNat 64 bs.length) }
  refine ⟨t,?_,?_,rcx,r11,rfl⟩
  · have vis : visible (returned u result) =
        {visible u with toIntRegs := (visible u).set .rax result} := rfl
    rw [vis,entry]
    refine ⟨m.flat,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,?_,m.system,m.forward⟩
    · intro g ne
      cases g <;> first | rfl | contradiction | exact m.regs _ ne
    · change s.files = _
      simp only [View.note,List.foldl_append,List.foldl_cons,List.foldl_nil,updateFiles,m.files]
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  intro _ g ne
  simp at ne
  simp [t,MachineState.writeRegister,ne]

theorem _root_.Rivet.Syscall.gettid (pc : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2^47)
    (number : s.registers .rax = BitVec.ofNat 64 Sysno.gettid.number) :
    Reaches s {registers := [.rax,.rcx,.r11]} (fun t => ∃ rcx r11,
      t = { ((s.writeRegister .rax s.kernel.tid).writeRegister .rcx rcx).writeRegister .r11 r11 with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine Syscall.query (call := .gettid) location fetched decoded low number rfl rfl ?_
  intro S u v f W Q exit system n done
  rw [dispatch,callNumber,n]
  rw [system.tid] at done
  exact ⟨⟨rfl,id⟩,trivial,done⟩

theorem _root_.Rivet.Syscall.getpid (pc : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2^47)
    (number : s.registers .rax = BitVec.ofNat 64 Sysno.getpid.number) :
    Reaches s {registers := [.rax,.rcx,.r11]} (fun t => ∃ rcx r11,
      t = { ((s.writeRegister .rax s.kernel.tid).writeRegister .rcx rcx).writeRegister .r11 r11 with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine Syscall.query (call := .getpid) location fetched decoded low number rfl rfl ?_
  intro S u v f W Q exit system n done
  rw [dispatch,callNumber,n]
  rw [system.pid] at done
  exact ⟨⟨rfl,id⟩,trivial,done⟩

theorem _root_.Rivet.Syscall.sched_yield (pc : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2^47)
    (number : s.registers .rax = BitVec.ofNat 64 Sysno.sched_yield.number) :
    Reaches s {registers := [.rax,.rcx,.r11]} (fun t => ∃ rcx r11,
      t = { ((s.writeRegister .rax 0#64).writeRegister .rcx rcx).writeRegister .r11 r11 with
        status := .running (pc + BitVec.ofNat 64 bs.length) }) := by
  refine Syscall.query (call := .sched_yield) location fetched decoded low number rfl rfl ?_
  intro S u v f W Q exit system n done
  rw [dispatch,callNumber,n]
  exact ⟨trivial,done⟩

theorem _root_.Rivet.Syscall.mmap (pc : U64) (s : MachineState)
    {bs : List Byte} (location : s.status = .running pc) (fetched : Has s pc bs)
    (decoded : Portable bs (.far .syscall)) (low : pc.toNat + bs.length ≤ 2 ^ 47)
    (number : s.registers .rax = 9#64) (hint : (s.registers .rdi).toNat < 2^47)
    (flags : s.registers .r10 = 34#64)
    {kind : Rivet.Access} (protection : Rivet.Access.ofProtection (s.registers .rdx) = some kind) :
    let size := ((s.registers .rsi).toNat + 4095) / 4096 * 4096
    Reaches s .all (fun final =>
      (∃ rcx r11 returned, (∃ buf, s.kernel.FreshMapping buf returned size) ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          memory := s.memory.storeBytes returned size (fun _ => 0)
          kernel := s.kernel.setAccess returned size kind
          status := .running (pc + BitVec.ofNat 64 bs.length) }) ∨
      (∃ rcx r11 returned, syscallError returned = true ∧
        final = { ((s.writeRegister .rax returned).writeRegister .rcx rcx).writeRegister .r11 r11 with
          status := .running (pc + BitVec.ofNat 64 bs.length) })) := by
  intro size
  have rights : isProtection (s.registers .rdx) = true ∧ kind.executable = false := by
    unfold Rivet.Access.ofProtection at protection
    split at protection
    · next eq => cases protection; rw [beq_iff_eq.mp eq]; decide
    split at protection
    · next eq => cases protection; rw [beq_iff_eq.mp eq]; decide
    split at protection
    · next eq => cases protection; rw [beq_iff_eq.mp eq]; decide
    contradiction
  refine Syscall.prove location fetched decoded low ?_
  intro X a v m σ p x endAt k stop u rcx r11 plain idle entry
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg (fun z : Visible => z.gpr) entry
  have vis (r : U64) : visible (returned u r) = {visible u with toIntRegs := (visible u).set .rax r} := rfl
  refine mmap_wp (X := X) (size := s.registers .rsi)
    ⟨idle.privateExit.alone,m.system.seeds,m.system.faults⟩ idle.privateExit.files (m.system.passes _)
    (by rw [gpr]; exact (m.regs .rax (by decide)).trans number)
    (by rw [gpr]; change (a.gpr.get (reg .rdi)).toNat < _; rw [m.regs .rdi (by decide)]; exact hint)
    (by rw [gpr]; exact m.regs .rsi (by decide))
    (by rw [gpr]; exact m.regs .rdx (by decide)) rights.1
    (by rw [gpr]; exact (m.regs .r10 (by decide)).trans flags) ?_ ?_
  · intro range y grant pos count keep pages next
    let after := {v with kernel.mm := y}
    have still := keep.plain (x := v.kernel) idle
    refine finish_wp (v := after) still rfl ?_
    suffices h : p.After x (visible (returned u range.address)) after by
      obtain ⟨j,step,there⟩ := h
      exact fun _ => .inl ⟨j,step,{plain with},still,there⟩
    apply k
    have bytes : size = range.count * pageBytes := by
      rw [count]
      simp [size,pagesFor,pageBytes,Bits.toNat]
    have fresh := grant.region m.flat pos
    rw [bytes]
    refine ⟨_,?_,Internal.MachineState.SameExcept.all ?_,.inl ⟨rcx,r11,range.address,fresh,rfl⟩⟩
    · rw [vis,entry]
      have placed := m.flat.fresh grant protection (y := after.kernel) pages next
      refine ⟨placed,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,m.files,
        keep.system m.system rfl rfl rfl (mappedActive m.system.active pages) ?_,m.forward⟩
      · intro g ne
        cases g <;> first | rfl | contradiction | exact m.regs _ ne
      · have addr := grant.address
        have positive := grant.positive
        simp only [Kernel.setAccess]
        split
        next inside =>
          have le : range.address.toNat ≤ 0 := inside.1
          unfold pageBytes at addr
          omega
        exact m.system.null
    funext b
    simp only [MachineState.code,Kernel.setAccess,Memory.storeBytes]
    split
    next inside =>
      rw [m.flat.absent _ (grant.free _ ((grant.inside b).mpr inside)),rights.2]
      rfl
    rfl
  intro err y n allowed keep pages next
  let after := {v with kernel.mm := y, trace := withNotice 0 v.trace n}
  have still := keep.plain (x := v.kernel) idle
  refine finish_wp (v := after) still rfl ?_
  suffices h : p.After x (visible (returned u (negErrno err))) after by
    obtain ⟨j,step,there⟩ := h
    exact fun _ => .inl ⟨j,step,{plain with},still,there⟩
  apply k
  refine ⟨_,?_,Internal.MachineState.SameExcept.all ?_,.inr ⟨rcx,r11,negErrno err,allowed,rfl⟩⟩
  case refine_2 => rfl
  rw [vis,entry]
  have active (q : Nat) : y.lazyFree q = false := by
    rw [MmState.lazyFree,pages]
    exact m.system.active q
  have stored : Flat X s after := by
    constructor
    · change Layout X s.kernel y.pages y.nextFrame v.mem
      rw [pages,next]
      exact m.flat.toLayout
    · exact m.flat.low
    · simp only [after,pages]; exact m.flat.byte
  refine ⟨stored,rfl,?_,m.zf,m.cf,m.sf,m.ov,m.fs,m.xmm,?_,
    keep.system m.system rfl rfl rfl active m.system.null,m.forward⟩
  · intro g ne
    cases g <;> first | rfl | contradiction | exact m.regs _ ne
  change s.files = (withNotice 0 v.trace n).foldl updateFiles X.initial
  cases n
  · exact m.files
  simp [withNotice,List.foldl_append,updateFiles,m.files]

end Rivet.Internal
