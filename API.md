# Rivet API

Public names live in `Rivet`; instruction and syscall contracts live in `Rivet.Contract`. Never reference `Rivet.Internal`.

Start every proof file with:

```lean
module
public import Rivet
@[expose] public section
open Rivet
```

- `module` stops Lean from unfolding model internals (preventing slowness and recursion-limit hits).
- Never use `bv_decide` (introduces `Lean.ofReduceBool`). Avoid raw `omega`/`bv_omega` inside `Block` proofs (unbudgeted and reads the full context; use `rivet_arith`, or extract a small standalone lemma).

## Effects

`Block entry e` asserts that execution from any state satisfying `entry` realizes the
effect `e` whenever its precondition holds.
Use `abbrev` so read-back can see the fields. The starting state and the proof of
`requires` are available when naming memory regions in `changes`.

```lean
abbrev saveRbx (stack : Region) : Effect where
  requires s := s.kernel.Writable stack ∧ stack.Has (s.registers .rsp - 8#64) 8
  changes s h := { registers := [.rsp], memory := [stack.at (s.registers .rsp - 8#64) 8 h.2] }
  ensures s t := t.registers .rsp = s.registers .rsp - 8#64 ∧
    readLittleEndian t.memory (t.registers .rsp) 8 = s.registers .rbx
```

- `entry : MachineState → Prop` can be `code.at pc`, a user-defined invariant, or
  `Starts file layout args env stack`. The predicate `code.at pc s` means
  `s.Holds code ∧ s.status = .running pc`.
- Start a proof with `intro s start pre`. Here `start : entry s` and `pre : e.requires s`.
  The original state determines `e.changes s pre` and `e.ensures s` throughout the proof.
  For fixed changes write `changes _ _ := ...`. The default precondition is `True`.
- `Block (code.at pc) (e.endingAt exit)` adds `t.status = .running exit` to the
  postcondition. For a return or multiple exits, state the final status directly in
  `ensures`. Flags and status are outside the frame. A block can take zero steps.
- `rivet_call` checks both the entry and the precondition at the current state.
  Use `(entry := proof)` or `(pre := proof)` to supply either explicitly.

## Tactics

Rivet tactics and `simp only [rivet]` share spelling rules and literal evaluations. Add a rewrite with `@[rivet]` or use `attribute [local rivet] BitVec.toNat_signExtend` within a section. Rewrite toward one consistent form and leave arithmetic reasoning to `rivet_arith`.

### `rivet_step`
- Forms: `rivet_step`, `rivet_step as t`, `rivet_step if h`, `rivet_step as t if h`, `rivet_step to <addr>`, `rivet_step to <addr> as t`.
- `jcc`, `cmpxchg`, `bsr`, `rep stos` and `rep movs` whose condition simplifies to `True`/`False` step without `if`; `to <addr>` stops before undecided ones and fallible syscalls.
- `as t` names the state `t` and equations `t_status`, `t_registers`, `t_memory`, `t_kernel`, `t_files`, `t_zeroFlag`, `t_carryFlag`, `t_signFlag`, `t_overflowFlag`, `t_xmmRegisters`, `t_code`. Unused prior states are auto-cleared.
- Every store introduces `mₙ` and `mₙ_def : mₙ = m.storeBytes ...`.
- Undecided `jcc` (`taken`/`fallthrough`), `cmpxchg` (`exchanged`/`failed`), `bsr` (`zero`/`found`), `rep stos`/`rep movs` (`empty` when `rcx = 0`, else `stored`/`moved`) and fallible syscalls (`read`, `write`, `readv`, `writev`, `lseek`, `close`, `ioctl`, `mmap`, `mprotect`, `munmap`, `brk`, `sched_getaffinity`) require `if h` (and only they allow it). Fallible syscalls bind fresh return variables (`rename_i ret`, `rename_i pos moved` or `rename_i written`). `mmap` and `brk` zero outside existing regions, so their blocks need `Changes.all`.
- `syscall` dispatches on literal `rax` (`0` read, `1` write, `8` lseek, `9` mmap, `10` mprotect, `11` munmap, `12` brk, `16` ioctl, `19` readv, `20` writev, `158` arch_prctl, `204` sched_getaffinity, `218` set_tid_address, `231` exit_group); see `Rivet.Contract.sys*`.
- `ret` and indirect `jmp`/`call` set `status` to a read value; if non-literal, state `have : t.status = .running <addr> := by ...` before stepping further.
- `rep stos`/`rep movs` do one element per step and ask that all `rcx` elements left be placed (`r.Has rdi (rcx.toNat * 8)` for `q`); a step leaving `rcx` nonzero stays on the instruction, so `status` is `if rcx = 1 then <next> else <same>`.
- Aligned XMM moves (`movaps`/`movdqa`) leave `p.toNat % 16 = 0` as a subgoal unless decided.

### `rivet_call`
- `rivet_call lemma arg1 arg2 (pre := proof) as q` — pass positional arguments up to (not including) the start state `s`.
- Missing proofs default to `rivet_known`. Named arguments are checked at the current state.
- `as q` introduces `q`, `q_kept : q.SameExcept prev c₁`, and `q_post : P q`. A top-level `∨` in `P` splits into one goal per branch.

### `rivet_known`
- Splits `∧`, `∀` and public `Prop` structures and tries both sides of `∨`. Supply arithmetic facts explicitly.

### `rivet_arith [h₁, h₂, ...]`
- Traces the goal and listed facts back to start, then runs `lia +ac` using **only** the listed facts under a fixed 20,000-heartbeat cap (`maxHeartbeats` does not change it).
- Splits `Prop` `structure` goals and listed hypotheses automatically. Never pass an uninstantiated `∀` fact.
- If `lia` reaches its case-split limit on a conjunction, try `and_intros <;> rivet_arith [facts]`.
- Auto-applies segment starts and region lengths (`simp only [rivet]` gives them too), not `Region.base_at`.

Use `set_option trace.Rivet.diagnostics true in` before a theorem to see all
unproved parts and the solver report. A solver assignment can omit constraints.

### Extract repeated arithmetic

Prove a fact about a word once, then apply it to the register. Here `d` is the
offset of the last requested byte. Round up to eight-byte words, then down to
groups of four words. This can copy up to seven extra bytes or leave up to
24 bytes for a tail loop.

```lean
theorem vectorBounds (d : BitVec 64) (small : d.toNat < 2^48) :
    let words := (d >>> 3) + 1#64
    let full := words &&& 0x3ffffffffffffffc#64
    full.toNat % 4 = 0 ∧
    8 * full.toNat ≤ d.toNat + 8 ∧
    d.toNat < 8 * full.toNat + 24 := by
  dsimp only
  rivet_arith [small]

example (s : MachineState) (spare : Nat)
    (small : (s.registers .rcx).toNat < 2^48)
    (room : (s.registers .rcx).toNat + 8 ≤ spare) :
    8 * (((s.registers .rcx >>> 3) + 1#64) &&& 0x3ffffffffffffffc#64).toNat ≤ spare := by
  have bounds := vectorBounds (s.registers .rcx) small
  rivet_arith [bounds, room]
```

### Closing & composing blocks
- `exact Block.done` proves the postcondition and frame via `rivet_known`. Supply either with `(post := ...)` or `(kept := ...)`.
- `Block.then (inner t entry pre) fun u kept post => ...` continues from `u`. Omit the continuation to forward the same postcondition and check the outer frame automatically.
- Given `first : u.SameExcept s c` and `last : t.SameExcept u c`, use `last.trans first` for `t.SameExcept s c`. This works even when the allowed registers are symbolic.
- Use `Block.loop inv measure initial body` for a loop.
- Multi-line `Changes` fields must start in the same column, or Lean reports `expected '}'`.

## Read-Back & Regions

- **Auto-substitution:** Hypotheses (and public fields of `Prop` `structure`s) of the form `loc = expr` at the start state — or at the end of a nested block that modified `loc` — substitute automatically. Direction matters (`expr = loc` is ignored); first match wins; intermediate stepped-state equalities are ignored; unfolds `abbrev`, `let`, and public `Prop` `structure` fields, never `def`.
- **Regions:** Name regions with `abbrev` (not `def`). `Region.at`, `readLittleEndian`, and `littleEndianAt` are opaque — rewrite with their lemmas in `Rivet/Laws/{Regions,Memory}.lean`.
- **Automatic geometry (literal offsets/sizes):**
  - `r.at p n` names the `n` bytes of `r` at pointer `p`. Rivet finds the placement proof with `rivet_known`, or you can pass it as a fourth argument. Two regions at pointers that are one expression plus or minus literals (`sp - 360#64`, `sp - 32#64`) resolve `Apart` and `Inside` automatically, as do segment regions.
  - `a.Apart b` means the regions share no byte. An empty region is apart from every region. For incompatible permissions in the same kernel, use `Kernel.All.apart` explicitly. For example, `mapping.unmapped.apart writable` separates a new mapping from a writable region.
  - For variable offsets or lengths, use `h.subrange` to prove a smaller placement. Given `h : r.Has p n`, `h.fits` gives `p.toNat + n ≤ 2^64`. To equate slices of different parents at the same pointer and length, use `ext <;> simp [Region.base_at, Region.length_at]`.
  - `Changes.memory` permits changes in the union of the listed regions. Automatic coverage looks for one enclosing region per store or nested allowance. If a write spans adjacent regions, list the combined span too, or supply `Block.done (kept := ...)` by hand.
  - For a symbolic change list, `kept.sameOn r sep` gives `r.Same s.memory t.memory` from `sep : ∀ q ∈ c.memory, r.Apart q`. Pass a final proof of `c.unrestricted = false` if needed.
- **Manual reads:**
  - For equality of two packed reads, `rw [← readSlice_eq_iff_readLittleEndian]` gives slice equality. Use `readSlice_eq_iff_readLittleEndian.mp h` to turn a slice equality into a word equality.
  - Split a slice crossing a write boundary with `readSlice_add`. Rewrite each part with `readSlice_storeBytes_inside` (written bytes) or `readSlice_storeBytes_apart` (original memory).
  - At byte offset `i`, `readSlice_bytesAt i` uses the original memory past the end of the list. `readLittleEndian_littleEndianAt i` extracts a word from an encoded number.
  - For any region inside a write, use `Region.Same.storeBytes_inside`. For a disjoint region, use `Region.Same.storeBytes_apart`. Then `same.readSlice placed` gives equality with the updated memory on the right.
- **Concrete memory:** Literal reads at literal addresses through `Starts` or `r.Same concrete m` evaluate automatically.
- **Quantified invariants (`∀` / `def`):** Prove a carry lemma from `r.Same m m'` and apply `h.carry (by rivet_known)`.

## Source Map & Tools

Read the Lean source directly for exact definitions, struct fields, contracts, and lemmas:
- `Rivet/Interpreter/` — `Syntax.lean`, `Memory.lean`, `Machine.lean`, `Decode.lean`
- `Rivet/Loader/` — `Exe.lean`, `Starts.lean` (`Starts`, `Auxv`, `StackString`)
- `Rivet/Laws/` — `Block.lean`, `Changes.lean`, `Regions.lean`, `Memory.lean`, `Files.lean`, `Instructions.lean` (`Rivet.Contract.*`), `Spelling.lean` (`@[rivet]`)

```sh
cargo run -p rivet-import -- ./prog --namespace F --output F.lean
cargo run -p rivet-check -- ./prog [args...]
```
