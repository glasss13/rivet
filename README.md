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

A function that adds its two arguments, using `rbx` as scratch and restoring it.

```lean
module
import Rivet
open Rivet

-- push rbx · mov rbx, rdi · add rbx, rsi · mov rax, rbx · pop rbx · ret
def sum : Code := Code.ofBytes 0x1000
  [0x53, 0x48, 0x89, 0xfb, 0x48, 0x01, 0xf3, 0x48, 0x89, 0xd8, 0x5b, 0xc3]

abbrev addArgs : Effect where
  changes _ _ := { registers := [.rax, .rbx] }
  ensures s t := t.registers .rax = s.registers .rdi + s.registers .rsi

theorem add_body : Block (sum.at 0x1001) (addArgs.endingAt 0x100a) := by
  intro s entry _
  rivet_step                                           -- mov rbx, rdi
  rivet_step                                           -- add rbx, rsi
  rivet_step                                           -- mov rax, rbx
  exact Block.done

abbrev addWithStack (stack : Region) : Effect where
  requires s := s.kernel.Writes stack ∧ stack.Has (s.registers .rsp - 8#64) 16
  changes _ _ := { registers := [.rax, .rsp], memory := [stack] }
  ensures s t :=
    t.status = .running s.returnAddress ∧
    t.registers .rax = s.registers .rdi + s.registers .rsi ∧
    t.registers .rsp = s.registers .rsp + 8#64

theorem sum_correct (stack : Region) : Block (sum.at 0x1000) (addWithStack stack) := by
  intro s entry pre
  rivet_step             -- push rbx
  rivet_call add_body    -- the body
  rivet_step             -- pop rbx
  rivet_step             -- ret
  exact Block.done
```

Each `rivet_step` executes one instruction. Memory is named regions, as the state is named
registers. The state also holds what the kernel keeps for the process, `s.kernel`: which addresses
it may read and write. An instruction that touches memory must be placed in a region the kernel
lets it read or write, here by `pre.2`, which places the 8 bytes `push` writes and the 8 bytes
`ret` reads. Ordinary instructions leave the kernel unchanged, so what it allows at the start it allows at every step.
No instruction changes the code either, so every step decodes the bytes `entry.1` says `s` holds.

Rivet reads every value back to the block's start: a register through the steps that did not
write it, memory through the stores into regions apart from it, and both through a nested block
that left them alone. A goal closes when, read that way, it is one of your hypotheses or its two
sides are the same. Rivet never searches and starts no arithmetic; what it cannot read back is
an error that says what to prove.

`Block.done` ends the block that way. It proves `ensures` and checks the allowed changes.
Every register outside `changes` has its original value, and every store is within the listed
regions. For example, the body changes `rbx`, but `pop` restores it by reading what `push`
stored. The return address is the same kind of read: 8 bytes past the saved `rbx`, so the push
did not touch it. Two pointers a literal distance apart, like `rsp` and `rsp - 8`, are compared by
that distance; any others are apart only when their regions are.

`rivet_call` runs a block you proved as a nested block. It starts it at the current state,
proves its preconditions the same way (`add_body` asks for its code and its entry address), and goes on
from the state it ends in, with its postcondition and what it left alone. A precondition it
cannot prove is an error at the call naming it; give it by name, `rivet_call f a (room := …)`.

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
