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

`Block s effect` packages the precondition, allowed changes and postcondition of a block.
Use `abbrev` so read-back can see the fields. The starting state and the proof of
`requires` are available when naming memory regions in `changes`.

```lean
abbrev saveRbx (stack : Region) : Effect where
  requires s := s.kernel.Writes stack ∧ stack.Has (s.registers .rsp - 8#64) 8
  changes s h := { registers := [.rsp], memory := [stack.at (s.registers .rsp - 8#64) 8 h.2] }
  ensures s t := t.registers .rsp = s.registers .rsp - 8#64 ∧
    readBytes t.memory (t.registers .rsp) 8 = s.registers .rbx
```

- Start a proof of `Block s e` with `intro pre`. The remaining goal is the ordinary
  `Block s (e.changes s pre) (e.ensures s)`. The frame stays relative to `s`.
  For fixed changes write `changes _ _ := ...`. The default precondition is `True`.
- `e.from code entry` means `Block s e` for every `s` holding `code` and running at
  `entry`. Use `intro s loaded pc pre` for a manual proof. State the desired final
  status in `ensures`. Flags and status are outside the frame, and a block can take zero steps.
- `e.at code entry exit` additionally requires the final status to be `.running exit`.
- `e.branch code head exit stop` describes one pass. Both paths must establish the
  effect. When `stop s` holds on entry the pass reaches `exit`, otherwise it returns to
  `head`. Use `Block.loop` to prove termination of the whole loop.
- `rivet_call` uses any of these theorems. It checks `e.requires` at the call site.
  Pass `(pre := proof)` to supply that proof explicitly.
- The original `Block s changes post` and `Block s changes post current` forms still
  work. The two declarations behind the overloaded name are `Effect.Block` and
  `Changes.Block`.

## Tactics

Rivet tactics and `simp only [rivet]` share spelling rules and literal evaluations. Add a rewrite with `@[rivet]` or use `attribute [local rivet] BitVec.toNat_signExtend` within a section. Rewrite toward one consistent form and leave arithmetic reasoning to `rivet_arith`.

### `rivet_verify`

- `rivet_verify` proves an `e.at` goal by introducing the arguments, running
  `rivet_step to` the concrete exit and closing with `Block.done`.
- `rivet_verify step` executes a single instruction, including a return with a dynamic target.
- `rivet_verify branch addr` steps to the conditional jump at `addr`, splits it,
  then checks the taken path against the left disjunct (back edge) and fallthrough
  against the right (exit). For a different layout or extra reasoning, use
  `rivet_step` and `Block.done` directly.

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
- `rivet_call lemma arg1 arg2 (precond := proof) as q` — pass positional arguments up to (not including) the start state `s`.
- `Prop` preconditions default to `rivet_known`; named `(precond := proof)` proofs are checked at the **current** state (use `by rivet_arith [...]`).
- `as q` introduces `q`, `q_kept : q.Except prev c₁`, and `q_post : P q`. A top-level `∨` in `P` splits into one goal per branch.

### `rivet_known`
- Closes goals with no arithmetic and no search. Splits `∧`, `∀`, and public `Prop` `structure`s; tries both sides of `∨`.

### `rivet_arith [h₁, h₂, ...]`
- Traces the goal and listed facts back to start, then runs `lia +ac` using **only** the listed facts under a fixed 20,000-heartbeat cap (`maxHeartbeats` does not change it).
- Splits `Prop` `structure` goals and listed hypotheses automatically. Never pass an uninstantiated `∀` fact.
- For nonlinear products `x * y`, `generalize x * y = p at *` first.
- Auto-applies segment starts and region lengths (`simp only [rivet]` gives them too), not `Region.at_base`.

### Closing & composing blocks
- `exact Block.done` (proves `Q` and `t.Except s c` via `rivet_known`), `exact Block.done proofOfQ` (`t.Except` still automatic).
- `Block.then (c₁ := c) (P := P) inner fun u kept post => ...` and `Block.loop inv measure holds body`.
- Multi-line `Changes` fields must start in the same column, or Lean reports `expected '}'`.

## Read-Back & Regions

- **Auto-substitution:** Hypotheses (and public fields of `Prop` `structure`s) of the form `loc = expr` at the start state — or at the end of a nested block that modified `loc` — substitute automatically. Direction matters (`expr = loc` is ignored); first match wins; intermediate stepped-state equalities are ignored; unfolds `abbrev`, `let`, and public `Prop` `structure` fields, never `def`.
- **Regions:** Name regions with `abbrev` (not `def`). `Region.at`, `readBytes`, and `littleEndianAt` are opaque — rewrite with their lemmas in `Rivet/Laws/{Regions,Memory}.lean`.
- **Automatic geometry (literal offsets/sizes):**
  - `r.at p n` names the `n` bytes of `r` at pointer `p`. Rivet finds the placement proof with `rivet_known`, or you can pass it as a fourth argument. Two regions at pointers that are one expression plus or minus literals (`sp - 360#64`, `sp - 32#64`) resolve `Apart` and `Inside` automatically, as do segment regions.
  - `a.Apart b` means the regions share no byte. An empty region is apart from every region. A region `mmap` or `brk` returned is apart from a mapped one by `mapped.free.apart writes`, from its `Kernel.Free` fact and the other region's `Kernel.Writes` or `Kernel.Reads` in the same kernel. Rivet does not derive it: state it where a read or a call needs it. `rivet_known` names this lemma when the fact is missing. Given a bound `h : a.base + a.length ≤ b.base`, use `unfold Region.Apart` then `rivet_arith [h]`.
  - A region made with `at` places itself, and a literal-sized `r.Has base len` covers literal-offset accesses inside it. Variable lengths/offsets need an explicit `have : r.Has p n := h.part ...`.
  - Given `h : r.Has p n`, Rivet uses the exact slice `r.at p n h` for reads, writes, permissions and change lists. If `full : r.length = n`, use `rw [h.at_eq_self full]` to replace that slice with `r`. This rewrite is explicit.
  - After `m.storeBytes p n src`, a read inside the write comes from `src`. A read apart from it comes from `m`. Split reads that cross a boundary. To prove agreement directly, use `Region.Same.storeBytes_inside h (Nat.le_of_eq full) m src` on all of `r`, or `Region.Same.storeBytes_apart h sep m src` on a region `q` with `sep : q.Apart r`. Both give `Region.Same` proofs usable with `.readSlice` and `readBytes_congr`.
  - `readBytes_littleEndianAt` extracts a word from an encoded number at a known byte offset. It also works independently of a write.
  - `Changes.memory` is a `List Region`. List the regions a block may modify directly, e.g. `{ memory := [buffer, stack.at sp 32] }`. Every store and each region a nested block may change must fit inside a single listed region.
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
