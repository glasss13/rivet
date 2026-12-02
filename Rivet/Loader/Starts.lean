module
public import Rivet.Loader.Exe
public import Rivet.Interpreter.Machine
public import Rivet.Laws.Code
@[expose] public section
namespace Rivet

structure Starts (file : Exe) (layout : Layout) (args : List (List (Fin 256)))
    (stack : Region) (s : MachineState) : Prop where
  status : s.status = .running layout.entry
  access : ∀ segment ∈ layout.segments, ∀ address, segment.region.Contains address →
    s.kernel.access address =
      if segment.writable then .readWrite
      else if segment.executable then .readExec
      else .readOnly
  same : ∀ segment ∈ layout.segments, segment.bytes.Same (segment.memory file) s.memory
  apart : ∀ segment ∈ layout.segments, stack.Apart segment.region
  stackWrites : s.kernel.Writes stack
  stackPages : stack.base % 4096 = 0 ∧ stack.length % 4096 = 0
  argvFits : stack.Has (s.registers .rsp) (8 * (args.length + 2))
  argc : readBytes s.memory (s.registers .rsp) 8 = BitVec.ofNat 64 args.length
  argvNull : readBytes s.memory (s.registers .rsp + BitVec.ofNat 64 (8 * (args.length + 1))) 8 = 0#64
  argv : ∀ i (h : i < args.length),
    let arg := args[i]
    let ptr := readBytes s.memory (s.registers .rsp + BitVec.ofNat 64 (8 * (i + 1))) 8
    (∀ b ∈ arg, b ≠ 0) ∧
    (s.registers .rsp).toNat + 8 * (args.length + 2) ≤ ptr.toNat ∧
    stack.Has ptr (arg.length + 1) ∧
    (∀ j (hj : j < arg.length), s.memory (ptr + BitVec.ofNat 64 j) = arg[j]) ∧
    s.memory (ptr + BitVec.ofNat 64 arg.length) = 0
  aligned : (s.registers .rsp).toNat % 16 = 0

theorem Starts.reads {file : Exe} {layout : Layout} {args : List (List (Fin 256))}
    {stack : Region} {s : MachineState}
    (starts : Starts file layout args stack s) (segment : Segment) (member : segment ∈ layout.segments) :
    s.kernel.Reads segment.region := by
  intro address inside
  have h := starts.access segment member address inside
  simp only [Kernel.readable, h]
  cases segment.writable <;> cases segment.executable <;> rfl

theorem Starts.writes {file : Exe} {layout : Layout} {args : List (List (Fin 256))}
    {stack : Region} {s : MachineState}
    (starts : Starts file layout args stack s) (segment : Segment) (member : segment ∈ layout.segments)
    (writable : segment.writable = true) : s.kernel.Writes segment.region := by
  intro address inside
  have h := starts.access segment member address inside
  simp [Kernel.writable, h, writable, Access.writable]

theorem Starts.holds {file : Exe} {layout : Layout} {args : List (List (Fin 256))}
    {stack : Region} {s : MachineState}
    (starts : Starts file layout args stack s) : s.Holds (file.code layout) := by
  intro address byte fetched
  unfold Exe.code at fetched
  split at fetched
  next segment found =>
    have checks := List.find?_some found
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checks
    obtain ⟨⟨exec, ro⟩, bounds⟩ := checks
    have member := List.mem_of_find?_eq_some found
    have inside : segment.bytes.Contains address := by
      simp only [Segment.bytes, Segment.region, Region.Contains, Region.part_base,
        Region.part_length, Region.root_base, Internal.Segment.mapStart_toNat]
      omega
    have mapped : segment.region.Contains address := by
      simp only [Segment.region, Segment.mapSize, Region.Contains, Region.root_base,
        Region.root_length, Internal.Segment.mapStart_toNat]
      omega
    have access := starts.access segment member address mapped
    simp only [exec, ro] at access
    simpa [MachineState.code, Kernel.executable, Access.executable, access,
      starts.same segment member address inside] using fetched
  next => contradiction

end Rivet
