# Rivet API

Start with `module` before `public import Rivet` to keep Lean from unfolding
model internals. Avoid `Rivet.Internal`. If only standard axioms are allowed,
avoid `bv_decide`, which can introduce a native axiom.

## Step to a branch, then reuse a block

Subtract one from RDI, clamping the result in RAX at zero. The subtraction
in the contract is on `Nat`, so we need to show that `dec` never wraps.

```lean
module
public import Rivet
open Rivet

def code := Code.ofBytes 0x1000
  [0x48, 0x89, 0xf8,  -- mov rax, rdi
   0x48, 0x85, 0xc0,  -- test rax, rax
   0x74, 0x03,        -- jz 0x100b
   0x48, 0xff, 0xc8]  -- dec rax

abbrev decrement : Effect where
  requires s := 0 < (s.registers .rax).toNat
  changes _ _ := { registers := [.rax] }
  ensures s t := (t.registers .rax).toNat = (s.registers .rax).toNat - 1

theorem dec_positive : Block (code.at 0x1008) (decrement.endingAt 0x100b) := by
  intro s entry positive
  rivet_step
  exact Block.done ⟨by rivet_known, by rivet_arith [positive]⟩

abbrev predecessor : Effect where
  changes _ _ := { registers := [.rax] }
  ensures s t := (t.registers .rax).toNat = (s.registers .rdi).toNat - 1

example : Block (code.at 0x1000) (predecessor.endingAt 0x100b) := by
  intro s entry _
  rivet_step to 0x1006
  rivet_step if h
  · exact Block.done ⟨by rivet_known, by rivet_arith [h]⟩
  · rivet_call dec_positive (pre := by rivet_arith [h])
    exact Block.done
```

`rivet_step to 0x1006` runs both instructions before `jz`. Then `rivet_step if h`
splits the proof. Rivet traces RAX back through `mov`, so `h` says the original
RDI is zero in the taken branch and nonzero in the fallthrough branch.
That second fact proves the precondition of `dec_positive`.

`rivet_call` works at any block entry, even after a jump. Pass positional
arguments before the state. Rivet supplies the current state and tries
`rivet_known` on remaining premises. Give missing proofs by name (`entry`
for the entry predicate). A `?_` inside a named argument leaves an unresolved placeholder.

`rivet_call k as q` names the resulting state `q`, with `q_post` and `q_kept`.
It splits a top-level `∨` in the postcondition into cases. Use `refine Block.then …`
to keep the disjunction intact or leave premises as goals.

If `k` proves the rest of the block, `exact Block.then (k s entry pre)` forwards
the postcondition and checks the outer frame. Combine two proofs of preservation
with the same change list using `last.trans first`.

## What Rivet can see

- Expose facts through `abbrev` or public `Prop` structures. Write
  `s.registers .rax = x` with the location on the left. The first matching
  equation wins at the block's start or where a nested block changed the
  location. Extra equalities about intermediate states are ignored.
- Inside block proofs, prefer `rivet_arith [h₁, h₂]` over `omega` or `bv_omega`
  because large machine-state contexts can make even trivial arithmetic time out.
  `rivet_arith` reads back the goal and listed facts, then gives only those
  facts to `lia`. Instantiate quantified facts first. Raising
  `maxHeartbeats` does not raise the tactic's budget. Avoid raising it unless necessary.
  If `lia` hits its case limit, try `and_intros <;> rivet_arith [facts]` on a conjunction.
- Use `set_option trace.Rivet.diagnostics true in` before a theorem to see
  all unproved parts and the solver report. A solver assignment can omit constraints.
- `attribute [local rivet] myLemma` adds a rewrite to both `simp only [rivet]`
  and Rivet's tactics.

## Memory

- `changes s pre` can use both the starting state and the proof of `requires`.
  List only the bytes that may change. A caller loses facts about the entire
  allowance unless the postcondition restores them.
- Use `Region.emptyAt p` for a zero-byte buffer with no parent. It needs no
  permissions and allows no changes. `r.Has p 0` still requires `p` to lie
  inside `r` or at its end.
- The listed regions form a union. Automatic coverage skips known empty
  allowances and looks for one enclosing region per remaining store or
  nested allowance. For a write spanning adjacent regions,
  also list the combined span or supply `Block.done (kept := …)`.
- Rivet compares literal offsets from a common base. Keep the same base expression
  across contracts. For variable offsets use `h.subrange`. Given `h : r.Has p n`,
  `h.fits` proves `p.toNat + n ≤ 2^64`.
- For a symbolic change list, `kept.sameOn r sep` gives `r.Same s.memory t.memory`
  from `sep : ∀ q ∈ c.memory, r.Apart q`. Pass a final proof of
  `c.unrestricted = false` if needed.
- For a single read, `rivet_known` can preserve `Q (readSlice s.memory p n)`
  across disjoint writes even when `Q` is opaque.
- For an invariant over many reads, state it about a fixed memory `m` and
  let `rivet_known` preserve `same : r.Same m s.memory`. Given `placed : r.Has p n`,
  `rw [same.readSlice placed]` turns a read of `m` into a read of `s.memory`.
- For equality of packed reads, `rw [← readSlice_eq_iff_readLittleEndian]`
  gives slice equality. Split a read crossing a write boundary with `readSlice_add`,
  then use `readSlice_storeBytes_inside` or `readSlice_storeBytes_apart` on each part.
- At byte offset `i`, `readSlice_bytesAt i` reads from the original memory past
  the list. `readLittleEndian_littleEndianAt i` extracts a word from an encoded number.

## Extract repeated arithmetic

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

## Lift a register calculation

Lift when you want to prove the math separately or reuse it across blocks.
For a one-off calculation, try `rivet_step` and `rivet_arith` first.

Give the first address, the address just past the last instruction, one
64-bit output register and a fresh name. Start where you know the inputs
and stop once you have the value the caller needs. Pick a straight-line
range of scalar register instructions. Step through memory accesses and
branches separately. If the result depends on an incoming flag, try
including the instruction that sets it. If that would cross a memory
access, use `rivet_step` through the instruction that reads the flag.

Run `lake exe rivet-lift` in the Lake project containing the image from
`rivet-import`. Give the module name, then one or more groups of four arguments.
Redirect stdout into an existing library directory, here `Proof/`.

```sh
lake build Lz4RoundTripImage
lake exe rivet-lift Lz4RoundTripImage \
  0x401560 0x40156b rbp firstMatch \
  0x401580 0x40158b rdx nextMatch > Proof/Matches.lean
lake build Proof.Matches
```

The CLI finds the single `Rivet.Code` defined in the image module. It checks
all the lifts before printing one importable Lean module to stdout. On failure
it exits nonzero, reports the error on stderr and prints no source. Redirect
to a fresh file because the shell truncates an existing file before Rivet runs.

### Using the generated proof

In this example, `firstMatch` counts matching bytes starting at the low end
of two words. It XORs the words and divides the number of trailing zero bits
by eight. The generated `firstMatch_spec` tells us which registers supply
those words and where the result ends up.

Prove that equal words match in all eight bytes, then use that fact at the
call site in a separate module.

```lean
module
import Proof.Matches
open Rivet Lz4RoundTripImage

theorem firstMatch_self (x : BitVec 64) : firstMatch x x = 8#64 := by
  rw [firstMatch, BitVec.xor_self]
  decide +kernel

theorem equal_words : Block (code.at 0x401560) {
    requires s := s.registers .rsi = s.registers .rdx
    changes _ _ := { registers := [.rsi, .rbp] }
    ensures _ t := t.status = .running 0x40156b ∧ t.registers .rbp = 8#64 } := by
  intro s entry h
  rivet_call firstMatch_spec as u
  rw [firstMatch_self] at u_post
  exact Block.done u_post
```

You can edit the generated module like any other Lean file. Inputs follow
their first use in the expression. Here `nextMatch` computes the same function
with different registers. To share the math proof, replace `nextMatch` with
`firstMatch` in the statement and `unfold` step of `nextMatch_spec`, then
delete the duplicate definition.

Read the next instruction before deciding what to keep in `ensures`.
The change list allows scratch registers to change. Add an equation for
each value you need later. If a following `jne` needs the zero flag, state
what `t.zeroFlag` holds or stop before the instruction that sets it. Match
the bit widths in the generated code, for example `1#64` and `0#64`. If a loop
proof rewrites a fact about all of memory, add `t.memory = s.memory`.
Recheck the proof after editing.

For a table lookup, rewrite the index in the block's postcondition with
your math lemma before stepping through the load. If `rivet_step` asks for
`r.Has address size`, try proving that fact first with
`have placed : r.Has address size := by constructor <;> rivet_arith`.

If `simp` stalls on a large constant in a separate arithmetic proof, try
`simp -implicitDefEqProofs [f]` with your function in place of `f`. This
records the rewrites so Lean can check them without expanding a large
product. For shifts on natural numbers, add `Nat.shiftRight_eq_div_pow`.
