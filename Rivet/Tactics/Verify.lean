module
public import Rivet.Tactics.ReadBack
public meta import Lean
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

-- Only the endpoint comes from the statement. The proof is ordinary stepping and read-back.
elab "rivet_verify" : tactic => withMainContext do
  let type ← whnfR (← getMainTarget)
  let some (_, _, _, exit) := type.app4? ``Effect.at
    | throwError "rivet_verify: expected an Effect.at goal, got{indentExpr type}"
  let some pc ← Fetch.addressValue? exit
    | throwError "rivet_verify: expected a concrete exit address, got {exit}"
  let target := Syntax.mkNumLit (toString pc)
  evalTactic (← `(tactic| ((repeat intro); rivet_step to $target:num; exact Block.done)))

macro "rivet_verify" &" step" : tactic =>
  `(tactic| ((repeat intro); rivet_step; exact Block.done))

macro "rivet_verify" &" branch " pc:term : tactic =>
  `(tactic| (repeat intro
             rivet_step to $pc
             rivet_step if more
             case taken => exact Block.done (.inl (by rivet_known))
             case fallthrough => exact Block.done (.inr (by rivet_known))))

end Rivet.Internal
