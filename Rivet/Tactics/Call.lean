module
public import Rivet.Tactics.ReadBack
public meta import Lean
-- `rivet_call block args (name := proof)* (as q)?`: runs the block from the current state and goes on
-- from its end with the postcondition and the change in scope.
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

syntax (name := rivetCall) "rivet_call " term:max (ppSpace colGt (Lean.Parser.Term.namedArgument <|> term:max))*
  (" as " ident)? : tactic

@[tactic rivetCall] meta partial def evalRivetCall : Tactic := fun stx => withMainContext <| reporting m!"rivet_call" do
  let main ← getMainGoal
  let pending := (← getGoals).tail
  let goalArgs := (← blockGoal "rivet_call" main).getAppArgs
  let positional := stx[2].getArgs.filter (·.getKind != ``Lean.Parser.Term.namedArgument)
  let named := stx[2].getArgs.filter (·.getKind == ``Lean.Parser.Term.namedArgument)
  let head : TSyntax `term := ⟨stx[1]⟩
  let applied ← if positional.isEmpty then pure head else `($head $(positional.map (⟨·⟩))*)
  let given ← withoutRecover <| Tactic.elabTerm applied none (mayPostpone := true)
  let type ← whnfR (← inferType given)
  let (holes, _, result) ← forallMetaTelescopeReducing type
  let names ← holes.mapM fun hole => return (← hole.mvarId!.getDecl).userName
  let result ← whnfR result
  unless result.isAppOfArity ``Internal.Reaches 4 do throwError "rivet_call: not a block:{indentExpr result}"
  unless ← isDefEq (result.getArg! 3) goalArgs[3]! do
    throwError "rivet_call: the block starts at `{result.getArg! 3}`, but the current state is \
      {← ReadBack.describe goalArgs[3]!}. Omit the state and give premises by name."
  let mut supplied := #[]
  for argument in named do
    let name := argument[1].getId
    if supplied.contains name then
      logWarningAt argument m!"rivet_call: duplicate argument `{name}`. Supply it once."
    let some index := names.idxOf? name | do
      let remaining ← (holes.zip names).filterM fun (hole, _) => return !(← hole.mvarId!.isAssigned)
      let hint := if remaining.isEmpty then m!"No arguments remain." else
        m!"Remaining arguments: {MessageData.joinSep (remaining.toList.map fun (_, n) => m!"`{n}`") ", "}."
      throwErrorAt argument "rivet_call: unknown argument `{name}`. {hint}"
    supplied := supplied.push name
    let hole := holes[index]!
    let value ← withoutRecover <| Tactic.elabTermEnsuringType argument[3] (← hole.mvarId!.getType)
    if ← hole.mvarId!.isAssigned then
      unless ← isDefEq hole value do
        if hole == result.getArg! 3 then
          throwErrorAt argument "rivet_call: the block must start at {← ReadBack.describe goalArgs[3]!}, \
            but you supplied `{value}`. Omit the state argument."
        throwErrorAt argument "rivet_call: argument `{name}` is already fixed to `{← instantiateMVars hole}`, \
          but you supplied `{value}`."
    else
      hole.mvarId!.assign value
  let cached ← IO.mkRef (none : Option ReadBack.Walk)
  let index : TacticM ReadBack.Walk := do
    if let some w ← cached.get then return w
    let w ← ReadBack.Walk.make main
    cached.set (some w)
    return w
  for (hole, name) in holes.zip names do
    let goal := hole.mvarId!
    if ← goal.isAssigned then continue
    unless ← isProp (← goal.getType) do throwError "rivet_call: give the block its argument `{name}`"
    try
      discard <| Tactic.run goal do ReadBack.proveKnown goal index
    catch error =>
      throwError "rivet_call: the block's precondition `{name}` is not proved. Give it: `({name} := …)`.\n\
        {error.toMessageData}"
  let name (suffix : String) : TacticM Name :=
    if stx[3].getNumArgs > 0 then pure (stx[3][1].getId.appendAfter suffix)
    else mkFreshUserName (if suffix.isEmpty then `s else `h)
  let call ← instantiateMVars (mkAppN given holes)
  let args := (← whnfR (← inferType call)).getAppArgs
  let postName ← name "_post"
  let rest ← main.withContext do
    withLocalDeclD (← name "") (mkConst ``MachineState) fun next => do
    withLocalDeclD (← name "_kept") (mkApp3 (mkConst ``MachineState.SameExcept) next args[0]! args[1]!) fun kept => do
    withLocalDeclD postName (args[2]!.beta #[next]) fun post => do
      let target := mkApp4 (mkConst ``Internal.Reaches) goalArgs[0]! goalArgs[1]! goalArgs[2]! next
      let rest ← mkFreshExprSyntheticOpaqueMVar target (← main.getTag)
      main.assign (← mkAppM ``Block.then #[call, ← mkLambdaFVars #[next, kept, post] rest])
      (← ways rest.mvarId! post.fvarId! postName).filterMapM fun (goal, post) => goal.withContext do
        let walk ← ReadBack.Walk.make goal (except := #[post])
        walk.readBack goal #[post] (target := false)
  setGoals (rest.toList ++ pending)
where
  -- A postcondition that is an `∨` is one way out per side: a goal for each.
  ways (goal : MVarId) (post : FVarId) (name : Name) : MetaM (Array (MVarId × FVarId)) := goal.withContext do
    let type ← whnfR (← instantiateMVars (← post.getType))
    unless type.isAppOfArity ``Or 2 do return #[(goal, post)]
    let goal ← goal.replaceLocalDeclDefEq post type
    (← goal.cases post #[{ varNames := [name] }, { varNames := [name] }]).flatMapM fun case =>
      ways case.mvarId case.fields[0]!.fvarId! name

end Rivet.Internal
