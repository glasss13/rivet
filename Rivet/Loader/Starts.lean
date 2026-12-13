module
public import Rivet.Loader.Exe
public import Rivet.Interpreter.Machine
public import Rivet.Laws.Code
@[expose] public section
namespace Rivet

-- The value of the entry with `key`, or 0, as Linux's `auxv` lists each key at most once.
def auxvValue (entries : List (BitVec 64 × BitVec 64)) (key : BitVec 64) : BitVec 64 :=
  entries.foldl (fun value entry => if entry.1 == key then entry.2 else value) 0#64

abbrev StackString (stack : Region) (memory : Memory) (floor : Nat) (pointer : BitVec 64)
    (bytes : List (Fin 256)) : Prop :=
  (∀ b ∈ bytes, b ≠ 0) ∧ floor ≤ pointer.toNat ∧ stack.Has pointer (bytes.length + 1) ∧
    readSlice memory pointer (bytes.length + 1) = bytes ++ [0]

structure Auxv (file : Exe) (layout : Layout) (base : BitVec 64) (stack : Region) (memory : Memory)
    (entries : List (BitVec 64 × BitVec 64)) : Prop where
  fits : stack.Has base (16 * (entries.length + 1))
  pairs : ∀ i (h : i < entries.length), entries[i].1 ≠ 0#64 ∧
    readLittleEndian memory (base + BitVec.ofNat 64 (16 * i)) 8 = entries[i].1 ∧
    readLittleEndian memory (base + BitVec.ofNat 64 (16 * i + 8)) 8 = entries[i].2
  distinct : (entries.map Prod.fst).Nodup
  noVdso : 33#64 ∉ entries.map Prod.fst
  nullKey : readLittleEndian memory (base + BitVec.ofNat 64 (16 * entries.length)) 8 = 0#64
  nullValue : readLittleEndian memory (base + BitVec.ofNat 64 (16 * entries.length + 8)) 8 = 0#64
  phdr : ∀ addr, file.programHeaderAddress layout = some addr → auxvValue entries 3#64 = addr
  phent : auxvValue entries 4#64 = 56#64
  phnum : auxvValue entries 5#64 = BitVec.ofNat 64 (file.u16 56)
  pagesz : auxvValue entries 6#64 = 4096#64
  unprivileged : auxvValue entries 11#64 = auxvValue entries 12#64 ∧
    auxvValue entries 13#64 = auxvValue entries 14#64 ∧ auxvValue entries 23#64 = 0#64
  random : base.toNat + 16 * (entries.length + 1) ≤ (auxvValue entries 25#64).toNat ∧
    stack.Has (auxvValue entries 25#64) 16
  execfn : ∃ name, StackString stack memory (base.toNat + 16 * (entries.length + 1)) (auxvValue entries 31#64) name

structure Starts (file : Exe) (layout : Layout) (args env : List (List (Fin 256)))
    (stack : Region) (s : MachineState) : Prop where
  status : s.status = .running layout.entry
  access : ∀ segment ∈ layout.segments, ∀ address, segment.mappedRegion.Contains address →
    s.kernel.access address =
      if segment.writable then .readWrite
      else if segment.executable then .readExec
      else .readOnly
  same : ∀ segment ∈ layout.segments, segment.imageRegion.Same (segment.memory file) s.memory
  apart : ∀ segment ∈ layout.segments, stack.Apart segment.mappedRegion
  stackWritable : s.kernel.Writable stack
  stackPages : stack.base % 4096 = 0 ∧ stack.length % 4096 = 0
  tableFits : stack.Has (s.registers .rsp) (8 * (args.length + env.length + 3) + 16)
  argcBound : args.length < 2^31
  argc : readLittleEndian s.memory (s.registers .rsp) 8 = BitVec.ofNat 64 args.length
  argvNull : readLittleEndian s.memory (s.registers .rsp + BitVec.ofNat 64 (8 * (args.length + 1))) 8 = 0#64
  argv : ∀ i (h : i < args.length),
    StackString stack s.memory ((s.registers .rsp).toNat + 8 * (args.length + env.length + 3))
      (readLittleEndian s.memory (s.registers .rsp + BitVec.ofNat 64 (8 * (i + 1))) 8) args[i]
  envpNull : readLittleEndian s.memory (s.registers .rsp + BitVec.ofNat 64 (8 * (args.length + env.length + 2))) 8 = 0#64
  envp : ∀ i (h : i < env.length),
    StackString stack s.memory ((s.registers .rsp).toNat + 8 * (args.length + env.length + 3))
      (readLittleEndian s.memory (s.registers .rsp + BitVec.ofNat 64 (8 * (args.length + 2 + i))) 8) env[i]
  auxv : ∃ entries, Auxv file layout (s.registers .rsp + BitVec.ofNat 64 (8 * (args.length + env.length + 3)))
    stack s.memory entries
  aligned : (s.registers .rsp).toNat % 16 = 0
  breakStart : 4096 ≤ s.kernel.breakStart.toNat ∧ s.kernel.breakStart.toNat % 4096 = 0 ∧
    s.kernel.breakStart.toNat ≤ 2^63
  programBreak : s.kernel.programBreak = s.kernel.breakStart
  tid : 1#64 ≤ s.kernel.tid ∧ s.kernel.tid ≤ 0x7fffffff#64

theorem Starts.readable {file : Exe} {layout : Layout} {args env : List (List (Fin 256))}
    {stack : Region} {s : MachineState}
    (starts : Starts file layout args env stack s) (segment : Segment) (member : segment ∈ layout.segments) :
    s.kernel.Readable segment.mappedRegion := by
  intro address inside
  have h := starts.access segment member address inside
  simp only [h]
  cases segment.writable <;> cases segment.executable <;> rfl

theorem Starts.writable {file : Exe} {layout : Layout} {args env : List (List (Fin 256))}
    {stack : Region} {s : MachineState}
    (starts : Starts file layout args env stack s) (segment : Segment) (member : segment ∈ layout.segments)
    (writable : segment.writable = true) : s.kernel.Writable segment.mappedRegion := by
  intro address inside
  have h := starts.access segment member address inside
  simp [h, writable, Access.writable]

theorem Starts.holds {file : Exe} {layout : Layout} {args env : List (List (Fin 256))}
    {stack : Region} {s : MachineState}
    (starts : Starts file layout args env stack s) : s.Holds (file.code layout) := by
  intro address byte fetched
  unfold Exe.code at fetched
  dsimp only at fetched
  split at fetched
  next segment found =>
    have checks := List.find?_some found
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq] at checks
    obtain ⟨⟨⟨exec, ro⟩, lo⟩, hi⟩ := checks
    have member := List.mem_of_find?_eq_some found
    have inside : segment.imageRegion.Contains address := by
      simp only [Segment.imageRegion, Region.Contains, Region.base_at, Region.length_at]
      omega
    have mapped : segment.mappedRegion.Contains address := by
      simp only [Segment.mappedRegion, Segment.mapSize, Region.Contains, Internal.Region.root_base,
        Internal.Region.root_length, Internal.Segment.mapStart_toNat]
      omega
    have access := starts.access segment member address mapped
    simp only [exec, ro] at access
    simpa [MachineState.code, Access.executable, access,
      starts.same segment member address inside] using fetched
  next => contradiction

theorem Internal.Starts.readSlice {file : Exe} {layout : Layout} {args env : List (List (Fin 256))}
    {stack : Region} {s : MachineState} (starts : Starts file layout args env stack s)
    (address : BitVec 64) (size : Nat) (bytes : List (Fin 256))
    (ok : (List.range size).mapM (fun i => Internal.Exe.byte file layout (address + BitVec.ofNat 64 i)) = some bytes) :
    Rivet.readSlice s.memory address size = bytes := by
  suffices ∀ {xs : List Nat} {ys}, xs.mapM (fun i => Internal.Exe.byte file layout (address + BitVec.ofNat 64 i)) = some ys →
      xs.map (fun i => s.memory (address + BitVec.ofNat 64 i)) = ys from this ok
  intro xs; induction xs with
  | nil => rintro _ ⟨⟩; rfl
  | cons x xs ih =>
    intro ys h
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Internal.Exe.byte, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨seg, hfind, rfl⟩, _, hrest, hcons⟩ := h; cases hcons
    have hchk := List.find?_some hfind; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    rw [List.map_cons, ← starts.same seg (List.mem_of_find?_eq_some hfind) _ (by
      simp only [Segment.imageRegion, Region.Contains, Region.base_at, Region.length_at]; omega), ih hrest]

end Rivet
