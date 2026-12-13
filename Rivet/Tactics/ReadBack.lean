module
public import Rivet.Laws.Block
public import Rivet.Tactics.Step
public meta import Lean
-- `rivet_known` closes a goal that, read back by the walk, is a hypothesis or has two equal sides.
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

namespace ReadBack

meta initialize registerTraceClass `Rivet.diagnostics

-- Bound individual expressions in reports only. Keep both sides of an equality visible.
meta def diagnostic (message : MessageData) : MetaM MessageData := do
  if (← isTracingEnabledFor `Rivet.diagnostics) || (← getOptions).contains `pp.maxSteps then
    return ← addMessageContext message
  withOptions (pp.maxSteps.set · 160) <| addMessageContext message

meta def residual (type : Expr) : MessageData :=
  if let some (_, lhs, rhs) := type.eq? then indentD m!"{lhs} = {rhs}" else indentExpr type

-- `Changes.Covers c r`: a region the change lists that `r` lies in.
meta def covers (c r : Expr) : MetaM (Option Expr) := do
  let listed ← listItems (mkApp (mkConst ``Changes.memory) c)
  let regionType := mkConst ``Region
  for (item, index) in listed.zipIdx do
    let region ← instantiateMVars item
    let some inside ← Places.inside? r region | continue
    let mut proof ← mkAppOptM ``List.Mem.head #[regionType, item, ← mkListLit regionType (listed.toList.drop (index + 1))]
    for before in (listed.toList.take index).reverse do
      proof ← mkAppOptM ``List.Mem.tail #[regionType, none, before, none, proof]
    let member ← mkExpectedTypeHint proof (← mkAppM ``Membership.mem #[mkApp (mkConst ``Changes.memory) c, item])
    return some (← mkAppM ``Changes.Covers.inside #[member, inside])
  return none

-- `c.Same memory start`: every store between the two is placed in a region inside one the change lists,
-- and every region a nested block's change lists is. A start that a step made is read back as `memory` is.
meta partial def sameMemory (scope : Walk) (c memory start : Expr) : MetaM Expr := do
  let history := scope.history
  if memory == start then return ← mkAppOptM ``Changes.Same.refl #[c, memory]
  if let some (earlier, fact) := history.equations[start]? then
    let motive ← withLocalDeclD `m (mkConst ``Memory) fun m => do mkLambdaFVars #[m] (← mkAppM ``Changes.Same #[c, memory, m])
    return ← mkEqMPR (← mkCongrArg motive fact) (← sameMemory scope c memory earlier)
  if let some (earlier, base, length, bytes, fact) ← store? history memory then
    let which := describeStore history memory length base
    let places ← scope.placements base length
    let some (first, _) := places[0]? | throwError "{← which}is not placed in a region."
    let mut found := none
    for (r, placed) in places do
      if let some inside ← covers c r then found := some (r, placed, inside); break
    let some (r, placed, inside) := found
      | throwError "{← which}is into `{first}`. Could not find one listed region covering this write."
    let rest ← sameMemory scope c earlier start
    return mkAppN (mkConst ``Changes.Same.store)
      #[c, earlier, start, bytes, r, base, length, placed, inside, rest, memory, fact]
  if let some state := memory.app1? ``MachineState.memory then
    if let some (earlier, fact) := history.equations[memory]? then
      return ← mkAppM ``Changes.Same.of_eq #[fact, ← sameMemory scope c earlier start]
    let motive := mkApp (mkConst ``Changes.Covers) c
    let mut missing := none
    for (earlier, inner, kept) in history.keptBy state do
      match ← allRegions inner motive (covers c) with
      | .inl proof =>
        return ← mkAppOptM ``Changes.Same.nested #[c, inner, state, earlier, start, kept, ← mkEqRefl (mkConst ``Bool.false), proof,
          ← sameMemory scope c (mkApp (mkConst ``MachineState.memory) earlier) start]
      | .inr range => missing := missing <|> some range
    if let some range := missing then
      throwError "the nested block that ended in {← describe state} may change{indentExpr range}\n\
        Could not find one listed region covering this allowance."
  throwError "the memory{indentExpr memory}\nis not traced back to the block's start."

-- `c.SameXmm state s`, with no vector register looked at: no step from `s` to `state` wrote one, and each
-- nested block's change lists only vector registers `c` lists.
meta partial def sameXmm (history : History) (c state s : Expr) : MetaM (Option Expr) := do
  if state == s then return some (← mkAppOptM ``Changes.SameXmm.refl #[c, s])
  if let some (file, equation) := history.equations[mkApp (mkConst ``MachineState.xmmRegisters) state]? then
    let some earlier := file.app1? ``MachineState.xmmRegisters | return none
    let some rest ← sameXmm history c earlier s | return none
    return some (← mkAppM ``Changes.SameXmm.of_eq #[equation, rest])
  let listed ← changedRegisters c ``Changes.xmm
  for (earlier, inner, kept) in history.keptBy state do
    unless (← changedRegisters inner ``Changes.xmm).all listed.contains do continue
    let some rest ← sameXmm history c earlier s | continue
    let within ← withLocalDeclD `register (mkConst ``Xmm) fun register => do
      mkForallFVars #[register] (← mkArrow
        (← mkAppM ``Membership.mem #[mkApp (mkConst ``Changes.xmm) inner, register])
        (← mkAppM ``Membership.mem #[mkApp (mkConst ``Changes.xmm) c, register]))
    return some (← mkAppM ``Changes.SameXmm.nested #[kept, ← mkEqRefl (mkConst ``Bool.false), ← mkDecideProof within, rest])
  return none

-- `∀ register, register ∉ c.… → …`, the statement of `SameExcept` for a register file: a case for each
-- register, closed if the change lists it and a part to prove if not.
meta def unlisted (c : Expr) (listed : Name) (statement : Expr) : MetaM (Expr × Array (MVarId × Option MessageData)) := do
  let changed ← changedRegisters c listed
  let goal ← mkFreshExprSyntheticOpaqueMVar statement
  let (register, cases) ← goal.mvarId!.intro `register
  let (_, cases) ← cases.intro `out
  let mut found := #[]
  for case in ← cases.cases register do
    let leaf ← case.mvarId.withContext do
      let some out := (← getLCtx).findFromUserName? `out | unreachable!
      let some name := case.ctorName | unreachable!
      if changed.contains name then
        let some inside := (← instantiateMVars out.type).not? | unreachable!
        case.mvarId.assign (← mkAbsurd (← case.mvarId.getType) (← mkDecideProof inside) out.toExpr)
        return none
      return some (← case.mvarId.clear out.fvarId, m!"`{mkConst name}` is not in the change{indentExpr c}\n\
        so it must end as it started. If it does change, list it.")
    if let some (leaf, note) := leaf then found := found.push (leaf, some note)
  return (goal, found)

-- A goal's parts, each with what it is for when that is not what it says.
meta partial def leaves (scope : Walk) (goal : MVarId) : TacticM (Array (MVarId × Option MessageData)) :=
    goal.withContext do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  if type.isForall then return ← leaves scope (← goal.intro1P).2
  -- `t.SameExcept s c`: each register and vector register outside `c` is as it was, each store is into a
  -- region `c` lists, and the kernel and the files are as they were unless `c` lists them. Whatever `c`
  -- is, the code of `t` is the code of `s`.
  if let some (t, s, c) := type.app3? ``MachineState.SameExcept then
    if t == s then
      goal.assign (← mkAppOptM ``MachineState.SameExcept.refl #[s, c])
      return #[]
    let code ← mkFreshExprSyntheticOpaqueMVar
      (← mkEq (mkApp (mkConst ``MachineState.code) t) (mkApp (mkConst ``MachineState.code) s))
    if (← whnfD (mkApp (mkConst ``Changes.unrestricted) c)).isConstOf ``Bool.true then
      goal.assign (← mkAppOptM ``MachineState.SameExcept.all #[t, s, c, code, ← mkEqRefl (mkConst ``Bool.true)])
      return #[(code.mvarId!, none)]
    let statement ← inferType (← mkAppOptM ``MachineState.SameExcept.mk #[t, s, c])
    let .forallE _ registersType (.forallE _ xmmType _ _) _ := statement
      | throwError "rivet_known: unexpected statement{indentExpr statement}"
    let (registers, found) ← unlisted c ``Changes.registers registersType.bindingBody!
    let (xmm, found) ← match ← sameXmm scope.history c t s with
      | some same => pure (same, found)
      | none => do
        let (xmm, parts) ← unlisted c ``Changes.xmm xmmType.bindingBody!
        pure (xmm, found ++ parts)
    let memory ← try
        sameMemory scope c (mkApp (mkConst ``MachineState.memory) t) (mkApp (mkConst ``MachineState.memory) s)
      catch error =>
        throwError "could not prove memory preservation automatically for{indentExpr c}\n{error.toMessageData}\n\
          If several regions cover the span, list the span too or supply `Block.done (kept := ...)` by hand."
    -- The kernel or the files: as they were, unless the change lists them.
    let untouched (flag field : Name) (what : String) : MetaM (Expr × Option (MVarId × Option MessageData)) := do
      let listed := mkApp (mkConst flag) c
      let out ← mkEq listed (mkConst ``Bool.false)
      let same ← mkEq (mkApp (mkConst field) t) (mkApp (mkConst field) s)
      if (← whnfD listed).isConstOf ``Bool.true then
        return (← withLocalDeclD `out out fun h => do
          mkLambdaFVars #[h] (← mkAbsurd same h (← mkDecideProof (mkNot out))), none)
      let kept ← mkFreshExprSyntheticOpaqueMVar same
      return (mkLambda `out .default out kept, some (kept.mvarId!, some m!"the {what} is not in the \
        change{indentExpr c}\nso it must end as it started. If it does change, list it: `{flag.getString!} := true`."))
    let (kernel, kernelLeaf) ← untouched ``Changes.kernel ``MachineState.kernel "kernel"
    let (files, filesLeaf) ← untouched ``Changes.files ``MachineState.files "files"
    let guard := mkLambda `limited .default registersType.bindingDomain!
    goal.assign (← mkAppOptM ``MachineState.SameExcept.mk
      #[t, s, c, guard registers, guard xmm, guard memory, guard kernel, guard files, code])
    return found ++ kernelLeaf.toArray ++ filesLeaf.toArray |>.push (code.mvarId!, none)
  -- A place is one part: a lookup first, and its two bounds only when that finds nothing.
  if !type.isAppOf ``Region.Has && (← splits type) then
    return ← (← goal.constructor).toArray.flatMapM (leaves scope)
  return #[(← goal.replaceTargetDefEq type, none)]

-- Where each read of a part stopped short of the block's start.
meta def stops (scope : Walk) (type : Expr) : MetaM (Option MessageData) := do
  let history := scope.history
  let reads ← IO.mkRef (#[] : Array Expr)
  forEachExpr type fun e => do
    if e.hasLooseBVars then return
    if (location? e).isSome then
      unless (← reads.get).contains e do reads.modify (·.push e)
  let mut why := #[]
  for read in ← reads.get do
    if let some (listed, _) := registerFile? read then
      let state := read.appFn!.appArg!
      let register := read.appArg!
      let name := (← whnfR register).constName?.getD .anonymous
      let inside ← (history.keptBy state).filterM fun (_, c, _) => return (← changedRegisters c listed).contains name
      if let some (_, c, _) := inside[0]? then
        why := why.push m!"\nThe read of `{register}` stopped at the nested block that ended in {← describe state}: \
          `{register}` is in its change{indentExpr c}\nExpose the value you need in the postcondition."
      continue
    if let some state := read.app1? ``MachineState.kernel then
      unless (history.keptBy state).isEmpty do
        why := why.push m!"\nThe kernel was read back to the nested block that ended in {← describe state}: its change \
          lists the kernel. Expose the kernel facts you need in the postcondition."
      continue
    if read.isAppOfArity ``MachineState.files 2 then continue
    if let some state := read.app1? ``MachineState.files then
      unless (history.keptBy state).isEmpty do
        why := why.push m!"\nThe files were read back to the nested block that ended in {← describe state}: its change \
          lists the files. Expose the file facts you need in the postcondition."
      continue
    if let some (memory, address, size) := read.app3? ``readLittleEndian <|> read.app3? ``readSlice then
      if moves history memory then
        match (← scope.placements address size)[0]? with
        | none =>
          why := why.push m!"\nThe read{indentExpr read}\ncould not be placed. Prove a placement covering the read:{indentExpr (mkApp3 (mkConst ``Region.Has)
              (mkConst `r) address size)}\nfor the region `r` it lies in; `r.Has p r.length` places every part of `r`. \
              {← Places.nearby (← scope.places) address}"
        | some (r, _) =>
          if let (final, _, some whyStopped) ← scope.regionStep r memory then
            let (reason, own) ← whyStopped
            why := why.push m!"\nThe read{indentExpr read}\nplaced in `{r}`, {reason}"
            if let (true, some (_, _, _, stored, _)) := (own, ← store? history final) then
              if read.isAppOf ``readLittleEndian then
                why := why.push m!"\nFor equality of two packed reads, use `rw [← readSlice_eq_iff_readLittleEndian]` first."
              why := why.push m!"\nIf the slice crosses a write boundary, split with `readSlice_add`. Rewrite each part with \
                `readSlice_storeBytes_inside` or `readSlice_storeBytes_apart`. Check the value of the written bytes."
              if stored.isAppOf ``bytesAt then
                why := why.push m!"\nAfter rewriting with `mₙ_def` and `readSlice_storeBytes_inside`, \
                  `readSlice_bytesAt` gives the returned bytes and preserves the original tail on a short read."
    else if !(history.keptBy read.appArg!).isEmpty then
      why := why.push m!"\n`{read.getAppFn}` of {← describe read.appArg!} is the status or a flag after a \
        nested block. A change says nothing of them: only the block's postcondition does."
  return if why.isEmpty then none else some (MessageData.joinSep why.toList "")

-- For an error only: what a statement is about: its variables, and the registers, reads and fields it
-- reads.
meta def atomsOf (e : Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  let isAtom (sub : Expr) : MetaM Bool := do
    if sub.isFVar then
      return !((← inferType sub).getAppFn.constName?.any (isStructure env)) && !(← isProof sub)
    if (registerFile? sub).isSome || sub.isAppOfArity ``readLittleEndian 3 then return true
    let some name := sub.getAppFn.constName? | return false
    unless sub.getAppNumArgs == 1 && sub.appArg!.isFVar do return false
    unless (← getProjectionFnInfo? name).isSome do return false
    return !(← inferType sub.appArg!).isConstOf ``MachineState
  let found ← IO.mkRef (#[] : Array Expr)
  forEachExpr e fun sub => do
    if sub.hasLooseBVars then return
    if (← isAtom sub) && !(← found.get).contains sub then found.modify (·.push sub)
  found.get

-- For an error only: where two statements first differ.
meta partial def differ (a b : Expr) : MetaM (Expr × Expr) := do
  if a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
    let pairs ← (a.getAppArgs.zip b.getAppArgs).filterM fun (x, y) => return !(← withReducible <| isDefEq x y)
    if let #[(x, y)] := pairs then return ← differ x y
  return (a, b)

-- For an error only: a hypothesis that says `type` once definitions are unfolded. Never used to close.
meta def unfolded (type : Expr) (facts : Array (Expr × Expr)) : MetaM (Option MessageData) := do
  for (proof, part) in facts do
    unless part.getAppFn == type.getAppFn do continue
    let start ← IO.getNumHeartbeats
    let same ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun context => { context with initHeartbeats := start, maxHeartbeats := 200 * 1000 })
        (withNewMCtxDepth <| isDefEq part type))
      (fun _ => pure false)
    if same then
      let (theirs, ours) ← differ part type
      return some m!"\nThe hypothesis{indentD m!"{proof} : {part}"}\nsays this with{indentExpr theirs}\nfor{indentExpr ours}\n\
        which are the same only by unfolding a definition. Rivet compares statements as written, through \
        `abbrev`s only: state both one way."
  return none

-- A part closes when it is a hypothesis or part of one, an instance of a general one, or has two
-- equal sides.
meta def finish (w : Walk) (goal : MVarId) (facts : Array (Expr × Expr)) : TacticM Bool :=
    goal.withContext do
  if ← withReducible goal.assumptionCore then return true
  let type ← instantiateMVars (← goal.getType)
  -- A place, what the kernel allows, and two regions apart: lookups.
  let found ← match_expr ← whnfR type with
    | Region.Has r pointer size => Places.has? (← w.places) r pointer size
    | Region.Apart r other => Places.apart? (← w.places) r other
    | Kernel.All kernel r test => Places.all? (← w.places) kernel r test
    | _ => pure none
  if let some proof := found then
    goal.assign proof
    return true
  for (proof, part) in facts do
    if ← withReducible <| isDefEq part type then
      goal.assign proof
      return true
  -- Not full `rfl`: it unfolds word arithmetic. `x ≤ x` has two equal sides too.
  if ← Step.closes (← `(tactic| with_reducible first | rfl | exact Nat.le_refl _ | exact BitVec.le_refl _)) goal then
    return true
  -- Literals alone, however spelled (`4106#64 = 4106`): evaluated.
  if !type.hasFVar && !type.hasMVar then
    if ← Step.closes (← `(tactic| decide)) goal then return true
  for (proof, part) in facts do
    if part.isForall then
      let proof ← Term.exprToSyntax (← mkExpectedTypeHint proof part)
      if ← Step.closes (← `(tactic| with_reducible apply $proof <;> with_reducible assumption)) goal then return true
  return false

-- A status asked for at one address, where the steps say the block is at another.
meta def elsewhere (type : Expr) : MetaM (Option MessageData) := do
  let some (_, status, asked) := type.eq? | return none
  let some state := status.app1? ``MachineState.status | return none
  let some asked := asked.app1? ``ExecutionStatus.running | return none
  let some asked ← Fetch.addressValue? asked | return none
  let some (_, at_, _) ← Step.findPc? state | return none
  if at_ == asked then return none
  return some m!"\nThe block is at 0x{Fetch.hex at_}. The goal requires 0x{Fetch.hex asked}. \
    Check the endpoint. If the path reaches it, use `rivet_step to 0x{Fetch.hex asked}` first."

meta partial def close (scope : Walk) (leaf : MVarId) (facts : Array (Expr × Expr))
    (frame := false) : TacticM (Option MessageData) :=
    leaf.withContext do
  let type ← instantiateMVars (← leaf.getType)
  if type.isAppOfArity ``Eq 3 then
    let result ← scope.walk type
    if result.expr.isConstOf ``True then
      leaf.assign (← mkEqMPR (← result.getProof' type) (mkConst ``True.intro))
      return none
  if ← finish scope leaf facts then return none
  -- `state.Holds code`: what a hypothesis says a state of the same code holds. The code as written
  -- first: two codes at one address are not compared byte by byte.
  if let some (state, code) := type.app2? ``MachineState.Holds then
    let held ← scope.held state
    let found ← match held.find? (·.1 == code) with
      | some found => pure (some found)
      | none => held.findM? fun (other, _) => isDefEq other code
    if let some (_, proof) := found then
      leaf.assign proof
      return none
    return some (← diagnostic m!"{indentExpr type}\nI could not establish that {← describe state} holds this code.")
  -- `r.Same earlier later`: the region followed back from `later`.
  if let some (r, earlier, memory) := (← instantiateMVars (← leaf.getType)).app3? ``Region.Same then
    let mut final := memory
    let mut proof? := none
    let mut stop? := none
    while final != earlier do
      let mut next := final
      let mut step? := none
      for (proof, part) in facts do
        let some (other, from_, to_) := part.app3? ``Region.Same | continue
        if from_ == earlier && to_ == final then
          if let some sub ← Places.inside? r other then
            next := earlier
            step? := some (mkApp6 (mkConst ``Region.Same.inside) r other earlier final proof sub)
            break
      if step?.isNone then
        let (prev, step, why) ← scope.regionStep r final
        next := prev
        step? := step
        stop? ← liftMetaM (why.mapM id)
      let some step := step? | break
      proof? ← match proof? with
        | some after => some <$> mkAppM ``Region.Same.trans #[step, after]
        | none => pure (some step)
      final := next
    if final == earlier then
      leaf.assign (← match proof? with
        | some proof => pure proof
        | none => mkAppOptM ``Region.Same.refl #[r, earlier])
      return none
    return some (← diagnostic m!"{indentExpr (← leaf.getType)}\nFollowing `{r}` back from{indentExpr memory}\n\
      {match stop? with
        | some (reason, true) => m!"{reason} Use `Region.Same.storeBytes_inside` for the written part \
            and `Region.Same.storeBytes_apart` for the rest. Check that the new bytes agree with the requested memory."
        | some (reason, false) => reason
        | none => m!"ended at{indentExpr final}\nwhich is not the memory asked for."}")
  if let some (left, right) := type.app2? ``Or then
    let saved ← saveState
    let leftGoal ← mkFreshExprSyntheticOpaqueMVar left
    match ← closeAll leftGoal.mvarId! with
    | none => leaf.assign (← mkAppOptM ``Or.inl #[left, right, leftGoal]); return none
    | some whyLeft =>
      saved.restore
      let rightGoal ← mkFreshExprSyntheticOpaqueMVar right
      match ← closeAll rightGoal.mvarId! with
      | none => leaf.assign (← mkAppOptM ``Or.inr #[left, right, rightGoal]); return none
      | some whyRight =>
        saved.restore
        return some m!"\nI could not prove either side.\nLeft:{whyLeft}\nRight:{whyRight}"
  let some rest ← scope.readBack leaf | return none
  if ← finish scope rest facts then return none
  if let some why ← elsewhere type then return some why
  rest.withContext do
    let shown ← instantiateMVars (← rest.getType)
    for (source, part) in facts do
      unless part.getAppFn == shown.getAppFn || part.isForall do continue
      let result ← scope.walk part
      unless ← Places.same result.expr shown do continue
      rest.assign (← match result.proof? with
        | some equal => mkEqMP equal source
        | none => mkExpectedTypeHint source shown)
      return none
    let target := if type == shown || frame then residual shown else
      m!"{residual type}\nRead back as{residual shown}"
    let messages ← scope.notes type shown
    let notes := MessageData.joinSep messages.toList ""
    if let some (_, pointer, _) := shown.app3? ``Region.Has then
      return some (← diagnostic m!"{target}\nI could not place this entire range in the requested \
        region. {← Places.nearby (← scope.places) pointer} Use `placed.subrange` on a larger range or prove both bounds.{notes}")
    if shown.isAppOf ``Region.Apart then
      return some (← diagnostic m!"{target}\nI could not establish disjointness. \
        Supply an `Apart` fact or unfold `Region.Apart` and prove the bounds.{notes}")
    if (← whnfR shown).isAppOf ``Kernel.All then
      return some (← diagnostic m!"{target}\nI could not establish this permission. \
        Supply it for this region or an enclosing one in the relevant kernel.{notes}")
    if let some reason ← stops scope shown then
      let goal := if ← Places.same type shown then residual shown else target
      return some (← diagnostic m!"{goal}{reason}{notes}")
    if (shown.find? fun e => e.isFVar && scope.history.later.contains e.fvarId!).isSome then
      let env ← getEnv
      if let some name := shown.getAppFn.constName?.filter fun name => (env.find? name).any (·.isDefinition) then
        let memory := (shown.find? (moves scope.history ·)).isSome
        let carry := if memory then m!" If the predicate depends on unchanged bytes, you can also \
          transport an earlier fact using a lemma about `r.Same m m'`." else m!""
        return some (← diagnostic m!"{target}\nRivet does not unfold `{mkConst name}`. \
          Try `unfold {mkConst name}` or prove its fields separately.{carry}")
    if shown.eq?.any fun (_, lhs, rhs) => lhs.isAppOf ``MachineState.code && rhs.isAppOf ``MachineState.code then
      return some (← diagnostic m!"{target}\nI could not trace these states to the same code.")
    if frame then return some (← diagnostic m!"{target}{notes}")
    let spelling ← unfolded shown facts
    if spelling.isSome || !messages.isEmpty then
      return some (← diagnostic m!"{target}{spelling.getD m!""}{notes}")
    let atoms ← atomsOf shown
    let related := facts.filter fun (_, part) => atoms.any fun atom => (part.find? (· == atom)).isSome
    let hint := if related.isEmpty then m!"" else
      m!"\nRelated facts include {MessageData.joinSep (related.toList.take 3 |>.map fun (proof, _) => m!"`{proof}`") ", "}."
    let numeric := (shown.isAppOf ``Eq || shown.isAppOf ``LE.le || shown.isAppOf ``LT.lt) &&
      (shown.getAppArgs[0]?.any fun t => t.isConstOf ``Nat || t.isConstOf ``Int || t.isAppOf ``BitVec)
    let message ← diagnostic m!"{target}{hint}"
    return some (if numeric then .tagged `Rivet.arithmetic message else message)
where
  closeAll (goal : MVarId) : TacticM (Option MessageData) := do
    for (leaf, _) in ← leaves scope goal do
      if let some why ← close scope leaf facts then return some why
    return none

meta def proveKnown (start : MVarId) (index : TacticM Walk) : TacticM Unit := start.withContext do
  let wanted := (← instantiateMVars (← start.getType)).headBeta
  let work ← mkFreshExprSyntheticOpaqueMVar wanted
  let mut failures := #[]
  unless ← withReducible work.mvarId!.assumptionCore do
    let scope ← index
    let facts := scope.fields
    for (leaf, note) in ← leaves scope work.mvarId! do
      let asked ← leaf.withContext do addMessageContext m!"{← instantiateMVars (← leaf.getType)}"
      let failure ← reporting m!"rivet_known: the part{indentD (note.getD asked)}\nwas not closed" do
        return ← close scope leaf facts note.isSome
      if let some why := failure then
        failures := failures.push (match note with
          | some reason => m!"\n{reason}{why}"
          | none => why)
  unless failures.isEmpty do
    let full ← isTracingEnabledFor `Rivet.diagnostics
    let shown := if full then failures else failures.extract 0 3
    let more := if shown.size == failures.size then m!"" else
      m!"\n{failures.size - shown.size} more unproved parts. Use `set_option trace.Rivet.diagnostics true` for all."
    let hint := if shown.any (·.hasTag (· == `Rivet.arithmetic)) then
      m!"\nFor arithmetic, try `rivet_arith [facts]`." else m!""
    let goals := MessageData.joinSep shown.toList "\n"
    throwError (← diagnostic m!"rivet_known: unproved obligations{goals}{more}{hint}")
  start.assign (← instantiateMVars work)


@[tactic rivetKnown] meta def evalRivetKnown : Tactic := fun _ => withMainContext <| reporting m!"rivet_known" do
  let start ← getMainGoal
  let others := (← getGoals).tail
  proveKnown start (Walk.make start)
  setGoals others

end ReadBack

end Rivet.Internal
