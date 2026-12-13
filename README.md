# Rivet

A Lean 4 library for proving things about x86-64 machine code. You import a compiled
static binary, state what it should do, and step through its instructions until Lean accepts
the proof.

```sh
lake build
```

## What a theorem says

`Block entry e` says that from every state `s` satisfying `entry s` and `e.requires s`,
every sequence of CPU choices leads in finitely many steps to a state `t` satisfying `e.ensures s t`. Every register
and byte of memory outside `e.changes s pre` has its original value, where `pre` is
the proof of `e.requires s`. A fault is permanent, so requiring a final status of
`.running …` or `.exited …` also proves that nothing faulted on the way.

Lean decodes each instruction from executable bytes in live memory: `s.Holds code` says the
bytes of `code` are executable bytes of `s`.

What a proof does not cover:

- The CPU and Linux. `cargo run -p rivet-check -- ./prog [args...]` checks `Starts` against a real
  launch of a static ELF and compares each modeled step with native execution.
- Flags other than ZF, CF, SF and OF, instructions outside the supported subset, and concurrency.

## An example

This function adds `rdi` and `rsi`, using `rbx` as scratch. It saves `rbx` on the stack
and restores it before returning.

```lean
module
import Rivet
open Rivet

-- push rbx · mov rbx, rdi · add rbx, rsi · mov rax, rbx · pop rbx · ret
def sum : Code := Code.ofBytes 0x1000
  [0x53, 0x48, 0x89, 0xfb, 0x48, 0x01, 0xf3, 0x48, 0x89, 0xd8, 0x5b, 0xc3]

theorem add_body : Block (sum.at 0x1001) {
  changes _ _ := { registers := [.rax, .rbx] }
  ensures s t :=
    t.status = .running 0x100a ∧
    t.registers .rax = s.registers .rdi + s.registers .rsi } := by
  intro s entry _
  rivet_step to 0x100a   -- mov, add, mov
  exact Block.done

theorem sum_correct (stack : Region) : Block (sum.at 0x1000) {
  requires s := s.kernel.Writable stack ∧ stack.Has (s.registers .rsp - 8#64) 16
  changes s _ := { registers := [.rax, .rsp], memory := [stack.at (s.registers .rsp - 8#64) 8] }
  ensures s t :=
    t.status = .running s.returnAddress ∧
    t.registers .rax = s.registers .rdi + s.registers .rsi ∧
    t.registers .rsp = s.registers .rsp + 8#64 } := by
  intro s entry pre
  rivet_step             -- push rbx
  rivet_call add_body    -- mov, add, mov
  rivet_step             -- pop rbx
  rivet_step             -- ret
  exact Block.done
```

The first proof uses `rivet_step to` to run three instructions, stopping just before
`pop rbx`. The second proof uses `rivet_call add_body` to reuse that result. We could
also step through all six instructions in one proof.

Notice that `rbx` appears in the body's `changes` but disappears from the function's.
At `Block.done`, Rivet checks that `pop` restored the value saved by `push`.
The function needs 16 bytes of stack, eight for the saved register and eight for
the return address. Only the first eight may change.

## Reusing a block

Name an `Effect` when several blocks should satisfy the same contract. For example, these
two implementations both increment RAX. A caller that needs the carry flag preserved
would have to ask for that explicitly in `ensures`.

```lean
module
import Rivet
open Rivet

abbrev increment : Effect where
  changes _ _ := { registers := [.rax] }
  ensures s t := t.registers .rax = s.registers .rax + 1#64

def pair := Code.ofBytes 0x1000
  [0x48, 0xff, 0xc0,        -- inc rax
   0x48, 0x83, 0xc0, 0x01]  -- add rax, 1

theorem first : Block (pair.at 0x1000) (increment.endingAt 0x1003) := by
  intro s entry _
  rivet_step
  exact Block.done

theorem second : Block (pair.at 0x1003) (increment.endingAt 0x1007) := by
  intro s entry _
  rivet_step
  exact Block.done

abbrev addTwo : Effect where
  changes _ _ := { registers := [.rax] }
  ensures s t := t.registers .rax = s.registers .rax + 2#64

theorem twice {c : Code} {a b d : BitVec 64}
    (left : Block (c.at a) (increment.endingAt b))
    (right : Block (c.at b) (increment.endingAt d)) :
    Block (c.at a) (addTwo.endingAt d) := by
  intro s entry _
  rivet_call left
  rivet_call right
  exact Block.done

theorem pair_correct : Block (pair.at 0x1000) (addTwo.endingAt 0x1007) :=
  twice first second
```

`c.at a` says the state holds `c` and is running at `a`. The effect `increment.endingAt b`
adds a requirement that the final state is running at `b`. The proof of `twice` works
for any two implementations whose exit and entry agree at `b`. Each `rivet_call` checks
the entry and the effect's precondition, which defaults to `True`.

## Importing a binary

To work on a real binary, import a static ELF executable:

```sh
cargo run -p rivet-import -- ./prog --namespace Sum --output Sum.lean
```

The module contains the ELF pages, `Sum.file`, its checked `Sum.layout`, and `Sum.code`.
Each loadable segment has aliases for its mapped pages and byte range. A theorem about the whole
program can use `Block (Starts Sum.file Sum.layout args env stack) e`
with `changes _ _ := .all` in the effect. `Starts` supplies the entry address and code in memory.
After `intro s starts pre`, begin stepping with `rivet_step`.

## API

[API.md](API.md) explains how to compose blocks and which facts Rivet can use.
