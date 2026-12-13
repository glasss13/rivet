module
public import Rivet.Tactics.ReadBack
public meta import Lean
-- `rivet_arith [facts]`: proves an arithmetic goal about words and numbers with `lia` from the listed
-- facts alone, within a fixed budget that `maxHeartbeats` does not change. The goal and the facts are
-- read back to the block's start first, registers and memory.
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

syntax (name := rivetArith) "rivet_arith" (" [" term,* "]")? : tactic

namespace ReadBack

meta def arithBudget : Nat := 20000

-- Keep Lean's threshold messages, independent of the size of its solver context.
private meta partial def limits : MessageData → Array MessageData
  | .trace data header children =>
    if data.cls == `limit then #[header] else children.flatMap limits
  | .withContext context msg => (limits msg).map (.withContext context)
  | .withNamingContext naming msg => (limits msg).map (.withNamingContext naming)
  | .nest _ msg | .group msg | .tagged _ msg | .ofOriginatingSyntax _ msg => limits msg
  | .compose first second => limits first ++ limits second
  | _ => #[]

private meta def failureHints (goal : MVarId) (readType : Expr) : MetaM MessageData := goal.withContext do
  let types := (← getLCtx).foldl (init := #[readType]) fun types decl =>
    if decl.isImplementationDetail || !decl.type.hasFVar then types else types.push decl.type
  let mut product := none
  let mut atBase := false
  for type in types do
    let type ← instantiateMVars type
    if product.isNone then
      product := type.find? fun e => !e.hasLooseBVars && e.isAppOfArity ``HMul.hMul 6 &&
        (e.getArg! 4).hasFVar && (e.getArg! 5).hasFVar
    if !atBase then
      let found ← IO.mkRef false
      forEachExpr type fun e => do
        if !e.hasLooseBVars && e.isAppOfArity ``Region.base 1 then
          if (← Places.at? e.appArg!).isSome then found.set true
      atBase ← found.get
  let base := if atBase then m!"\nUse `Region.base_at` for the base of `r.at p n`." else m!""
  let mul := match product with
    | some p => m!"\n`{p}` has two variable factors. Prove a bound on the product separately if needed."
    | none => m!""
  diagnostic m!"{base}{mul}"

meta partial def arith (stx : Syntax) (fieldName : Name := .anonymous) : TacticM Unit := withMainContext do
  -- A record is proved field by field, as a listed record is given field by field. `lia` reads `∧` itself.
  let type ← whnfR (← instantiateMVars (← getMainTarget))
  let others := (← getGoals).tail
  if !type.isAppOf ``And && (← splits type) then
    for field in ← (← getMainGoal).constructor do
      setGoals [field]
      arith stx (← field.getTag)
    setGoals others
    return
  let terms := if stx[1].isNone then #[] else stx[1][1].getSepArgs
  let mut goal ← getMainGoal
  let original ← getLCtx
  let mut listed := #[]
  let mut given := #[]
  for term in terms do
    let proof ← instantiateMVars (← withoutRecover <| Tactic.elabTerm term none)
    listed := listed.push proof
    let type ← inferType proof
    unless ← isProp type do
      throwErrorAt term "rivet_arith: expected a proof, but `{term}` has type `{type}`."
    -- `lia` does not instantiate a general statement, so one would be silently unused.
    if let .forallE _ domain _ _ ← whnfR type then
      unless ← isProp domain do
        throwError "rivet_arith: the fact `{term}` is general: `{type}`. `lia` uses only facts about \
          the goal's terms; give it its arguments."
    for (part, partType) in ← parts proof type do
      let (fact, next) ← (← goal.assert (← mkFreshUserName `fact) partType part).intro1P
      given := given.push fact
      goal := next
  -- Check the arithmetic proof as a separate lemma under the same budget.
  let outer := goal
  let outerType ← goal.withContext do instantiateMVars (← goal.getType)
  let close : TacticM Unit := outer.withContext do
    outer.assign (← mkAuxTheorem outerType (← instantiateMVars (mkMVar outer)) (zetaDelta := true))
  -- The goal and the facts it may use, read back and in the `rivet` set's form, as every value Rivet
  -- writes is.
  let msb ← `(Lean.Parser.Tactic.simpLemma| BitVec.msb_eq_decide)
  let scope ← Walk.make goal (except := given) (extra := #[msb])
  let some read ← scope.readBack goal given | close; setGoals others; return
  goal := read
  let readType ← goal.withContext do instantiateMVars (← goal.getType)
  -- `lia` never instantiates a general fact, but `grind` still prepares each one, within the budget.
  let hidden ← goal.withContext do
    (← getLCtx).foldlM (init := #[]) fun hidden decl => do
      if decl.isImplementationDetail then return hidden
      if original.contains decl.fvarId && (← isProp decl.type) then return hidden.push decl.fvarId
      let .forallE _ domain _ _ ← whnfR (← instantiateMVars decl.type) | return hidden
      return if (← isProp decl.type) && !(← isProp domain) then hidden.push decl.fvarId else hidden
  for fact in hidden.reverse do
    goal ← goal.tryClear fact
  setGoals [goal]
  let start ← IO.getNumHeartbeats
  let proved ← IO.mkRef false
  let attempt := withTheReader Core.Context
    (fun context => { context.setOptions (maxHeartbeats.set context.options arithBudget) with
      initHeartbeats := start
      maxHeartbeats := arithBudget * 1000 })
    (do evalTactic (← `(tactic| lia +ac)); proved.set true; close)
  try
    tryCatchRuntimeEx attempt fun error => do
      if error.isMaxRecDepth then throw error
      let label := if fieldName.isAnonymous then m!"rivet_arith" else m!"rivet_arith, field `{fieldName}`"
      let spent := (← IO.getNumHeartbeats) - start
      let target ← goal.withContext do diagnostic (residual readType)
      -- Lean can report a timeout as an ordinary solver failure.
      if spent ≥ arithBudget * 1000 then
        let stage := if ← proved.get then "checking the arithmetic proof" else "solving the arithmetic goal"
        throwError "{label}: reached the {arithBudget}-heartbeat budget while {stage}.{target}\n\
          List fewer facts or prove a smaller lemma. `maxHeartbeats` does not change this budget."
      if error.isMaxHeartbeat || (← proved.get) then throw error
      let report := error.toMessageData
      unless report.hasTag (· == `grind) do throw error
      let thresholds := limits report
      let mut reason := m!"`lia` could not prove"
      if !thresholds.isEmpty then
        reason := MessageData.joinSep thresholds.toList "\n"
        if readType.isAppOf ``And && (← reason.toString).contains "splits :=" then
          reason := reason ++ m!"\nTry `and_intros <;> rivet_arith [facts]` to split the conjunction first."
      let full ← isTracingEnabledFor `Rivet.diagnostics
      let unused ← outer.withContext do
        let atoms := (← atomsOf outerType) ++ (← atomsOf readType)
        let mut found := #[]
        for (proof, part) in scope.fields do
          unless atoms.any fun atom => (part.find? (· == atom)).isSome do continue
          if (proof.find? fun e => e.isFVar && (given.contains e.fvarId! ||
              listed.any fun fact => (fact.find? (· == e)).isSome)).isSome then continue
          found := found.push m!"`{proof}`"
          if !full && found.size == 3 then break
        if found.isEmpty then return m!""
        diagnostic m!"\nRelated facts outside the list include {MessageData.joinSep found.toList ", "}."
      let names := (if full then terms.toList else terms.toList.take 5).map fun term => m!"`{term}`"
      let facts := if terms.isEmpty then m!"" else
        m!"\nListed facts: {MessageData.joinSep names ", "}{if terms.size > names.length then m!" and {terms.size - names.length} more" else m!""}."
      let detail := if full then
          m!"\nSolver context and generated assumptions follow. An assignment may be spurious.{indentD report}"
        else m!"\nUse `set_option trace.Rivet.diagnostics true` for the solver report."
      throwError "{label}: {reason}{target}{← failureHints goal readType}{facts}{unused}{detail}"
  finally
    IO.setNumHeartbeats start
  setGoals others

@[tactic rivetArith] meta def evalRivetArith : Tactic := fun stx => reporting m!"rivet_arith" (arith stx)

end ReadBack

end Rivet.Internal
