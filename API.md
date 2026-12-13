# Rivet API

Start with `module` before `public import Rivet` to keep Lean from unfolding
model internals. Avoid `Rivet.Internal`. If only standard axioms are allowed,
avoid `bv_decide`, which can introduce a native axiom.

## Composing blocks

`rivet_call` works at any block entry, even after a jump. If a local hypothesis
`k` proves the rest of the block with the desired postcondition, finish with

```lean
rivet_call k as q
exact Block.done q_post
```

Pass positional arguments before the state. Rivet supplies the current state
and tries `rivet_known` on remaining premises. Give missing proofs by name,
e.g. `rivet_call k (pre := by rivet_arith [h]) as q`. Use `_entry` for the entry
predicate. A `?_` inside a named argument leaves an unresolved placeholder.

`rivet_call` splits a top-level `∨` into cases, each with `q_post` and `q_kept`.
Use `refine Block.then …` to keep the disjunction intact or leave premises as goals.

## What Rivet can see

- Expose facts through `abbrev` or public `Prop` structures. Write
  `s.registers .rax = x` with the location on the left. The first matching
  equation wins at the block's start or where a nested block changed the
  location. Extra equalities about intermediate states are ignored.
- Each store or nested memory change must fit in one listed region. Rivet
  compares literal offsets from a common base. Use the same base expression
  across contracts. Even provably equal stack pointers from different states
  can fail this check.
- `rivet_arith [h₁, h₂]` reads back the goal and listed facts, then gives only
  those facts to `lia`. Instantiate quantified facts first. Raising
  `maxHeartbeats` does not raise the tactic's budget. Avoid raising it unless necessary.
- `attribute [local rivet] myLemma` adds a rewrite to both `simp only [rivet]`
  and Rivet's tactics.
