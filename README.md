# Rivet

A Lean 4 library for proving things about x86-64 machine code. You import a compiled
static binary, state what it should do, and step through its instructions until Lean accepts
the proof.

```sh
lake build
```

## What a theorem says

`Block s c Q` means that for every value the CPU might leave in its undefined flags, execution
from `s` reaches a state in finitely many steps that satisfies `Q` and is `s` except for the
change `c`: every register and every byte of memory that `c` does not list is as it was. What
the start state must satisfy is stated as ordinary hypotheses about `s`. A fault is permanent,
so a `Q` that requires `status = .running …` or `.exited …` also proves that nothing faulted on the way.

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

-- the body, a block of its own: from 0x1001 it changes rax and rbx
theorem add_body (s : MachineState) (loaded : s.Holds sum) (entry : s.status = .running 0x1001) :
    Block s { registers := [.rax, .rbx] }
      (fun t => t.status = .running 0x100a ∧ t.registers .rax = s.registers .rdi + s.registers .rsi) := by
  rivet_step                                           -- mov rbx, rdi
  rivet_step                                           -- add rbx, rsi
  rivet_step                                           -- mov rax, rbx
  exact Block.done

theorem sum_correct (stack : Region) (s : MachineState) (loaded : s.Holds sum)
    (entry : s.status = .running 0x1000)
    -- the kernel lets the function write (and read) its stack
    (writes : s.kernel.Writes stack)
    -- the caller's promise: 16 bytes of stack, the slot `push` uses and the return address
    (frame : stack.Has (s.registers .rsp - 8#64) 16) :
    -- all it changes: two registers and the stack
    Block s { registers := [.rax, .rsp], memory := [stack] }
      (fun f =>
        f.status = .running s.returnAddress ∧
        f.registers .rax = s.registers .rdi + s.registers .rsi ∧
        f.registers .rsp = s.registers .rsp + 8#64) := by
  rivet_step             -- push rbx
  rivet_call add_body    -- the body
  rivet_step             -- pop rbx
  rivet_step             -- ret
  exact Block.done
```

Each `rivet_step` executes one instruction. Memory is named regions, as the state is named
registers. The state also holds what the kernel keeps for the process, `s.kernel`: which addresses
it may read and write. An instruction that touches memory must be placed in a region the kernel
lets it read or write, here by `frame`, which places the 8 bytes `push` writes and the 8 bytes
`ret` reads. Ordinary instructions leave the kernel unchanged, so what it allows at the start it allows at every step.
No instruction changes the code either, so every step decodes the bytes `loaded` says `s` holds.

Rivet reads every value back to the block's start: a register through the steps that did not
write it, memory through the stores into regions apart from it, and both through a nested block
that left them alone. A goal closes when, read that way, it is one of your hypotheses or its two
sides are the same. Rivet never searches and starts no arithmetic; what it cannot read back is
an error that says what to prove.

`Block.done` ends the block that way. It proves `Q` of the current state, and it proves the
change: every register the change does not list is as it was, and every store went into a region
it lists. `rbx` is not listed, although the body changed it, because `pop` reads back what `push`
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

theorem first : increment.at pair 0x1000 0x1003 := by rivet_verify
theorem second : increment.at pair 0x1003 0x1007 := by rivet_verify

abbrev addTwo (exit : BitVec 64) : Effect where
  changes _ _ := { registers := [.rax] }
  ensures s t := t.status = .running exit ∧ t.registers .rax = s.registers .rax + 2#64

theorem pair_correct (s : MachineState) (loaded : s.Holds pair) (entry : s.status = .running 0x1000) :
    Block s (addTwo 0x1007) := by
  intro _
  rivet_call first
  rivet_call second
  exact Block.done
```

`increment.at` adds the code, entry and exit addresses to the effect. `rivet_verify`
steps to the exit and checks the result with `Block.done`. The caller combines the
proofs with `rivet_call`. Its own effect specifies the exit directly. The `intro _`
introduces the effect's precondition, which defaults to `True`.

## Importing a binary

To work on a real binary, import a static ELF executable:

```sh
cargo run -p rivet-import -- ./prog --namespace Sum --output Sum.lean
```

The module contains the ELF pages, `Sum.file`, its checked `Sum.layout`, and `Sum.code`.
Each loadable segment has aliases for its mapped pages and byte range. A theorem about the whole
program is a block from a state Linux starts it in, `starts : Starts Sum.file Sum.layout args env stack s`,
with every change allowed: `Block s .all Q`. `Starts` says where the program is and that its code
is in memory, so the proof begins with `rivet_step`.

## API

[API.md](API.md) lists everything a proof can use, by concept.
