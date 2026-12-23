module
public import Rivet.Laws.Instructions
public import Rivet.Laws.Spelling
public import Rivet.Tactics.Fetch
public import Rivet.Tactics.Walk
public meta import Lean.Meta.Tactic.Rfl
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.Assumption
public meta import Lean.Meta.Closure
public meta import Lean.Elab.Tactic.ElabTerm

public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

meta def reporting {α} (doing : MessageData) (tactic : TacticM α) : TacticM α :=
  tryCatchRuntimeEx tactic fun error => do
    if error.isMaxHeartbeat then
      throwError "{doing}: Lean's heartbeat limit was reached. Isolate a smaller goal or split the block."
    if error.isMaxRecDepth then throwError "{doing}: it reached Lean's recursion limit."
    throw error

meta def blockGoal (tactic : String) (goal : MVarId) : MetaM Expr := do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  if type.isAppOf ``Block then
    throwError "{tactic}: introduce the block's state and hypotheses first with `intro s entry pre`."
  if type.isForall && type.getForallBody.isAppOf ``Internal.Reaches then
    let names := type.getForallBinderNames
    throwError "{tactic}: introduce the remaining block hypotheses first with `intro {String.intercalate " " (names.map toString)}`."
  unless type.isAppOfArity ``Internal.Reaches 5 do
    throwError "{tactic}: goal is not a `Block`"
  return type

namespace Step

private meta def currentState (goal : MVarId) : MetaM Expr := do
  let state := (← blockGoal "rivet_step" goal).getArg! 4
  unless state.isFVar do throwError "rivet_step: the current state must be a variable"
  return state

private meta def fetch (scope : ReadBack.Walk) (state address : Expr) (pc : Nat) : MetaM (Expr × Expr × Expr) := do
  let mut failures := #[]
  for (code, holds) in ← scope.held state do
    match ← Fetch.prove code pc with
    | .ok (op, length, fetched) =>
      return (op, length, mkApp7 (mkConst ``Internal.MachineState.Holds.fetch) state code address length op holds fetched)
    | .error message => failures := failures.push (code, message)
  match failures with
  | #[] =>
    let start := ((← scope.walk (mkApp (mkConst ``MachineState.code) state)).expr.app1? ``MachineState.code).getD state
    throwError "rivet_step: no hypothesis says what code `{start}` holds. State it: `(loaded : {start}.Holds code)`, \
      or for a whole program `(starts : Starts file layout args env stack {start})`."
  | #[(_, message)] => throwError message
  | _ => throwError MessageData.joinSep (failures.toList.map fun (code, message) => m!"{message}, in the code{indentExpr code}") "\n"

-- The optional tag names the success branch of a fallible syscall.
meta def syscalls : List (Nat × String × Name × Option Name) :=
  [(0, "read", ``Rivet.Contract.sysRead, some `read), (1, "write", ``Rivet.Contract.sysWrite, some `written),
    (2, "open", ``Rivet.Contract.sysOpen, some `opened), (3, "close", ``Rivet.Contract.sysClose, some `closed),
    (5, "fstat", ``Rivet.Contract.sysFstat, some `stat),
    (8, "lseek", ``Rivet.Contract.sysLseek, some `sought), (9, "mmap", ``Rivet.Contract.sysMmap, some `mapped),
    (10, "mprotect", ``Rivet.Contract.sysMprotect, some `reprotected),
    (11, "munmap", ``Rivet.Contract.sysMunmap, some `unmapped), (12, "brk", ``Rivet.Contract.sysBrk, some `moved),
    (16, "ioctl", ``Rivet.Contract.sysIoctl, some `ioctl),
    (19, "readv", ``Rivet.Contract.sysReadv, some `read), (20, "writev", ``Rivet.Contract.sysWritev, some `written),
    (22, "pipe", ``Rivet.Contract.sysPipe, some `created),
    (72, "fcntl", ``Rivet.Contract.sysFcntl, some `result),
    (158, "arch_prctl", ``Rivet.Contract.sysArchPrctl, none),
    (204, "sched_getaffinity", ``Rivet.Contract.sysSchedGetaffinity, some `affinity),
    (218, "set_tid_address", ``Rivet.Contract.sysSetTidAddress, none),
    (221, "fadvise64", ``Rivet.Contract.sysFadvise64, some `advised),
    (228, "clock_gettime", ``Rivet.Contract.sysClockGettime, none),
    (231, "exit_group", ``Rivet.Contract.sysExitGroup, none),
    (275, "splice", ``Rivet.Contract.sysSplice, some `spliced),
    (326, "copy_file_range", ``Rivet.Contract.sysCopyFileRange, some `copied)]

meta def branches : List (Name × String × Name × Name) :=
  [(``Rivet.Contract.jcc, "a conditional jump", `taken, `fallthrough),
    (``Rivet.Contract.cmpxchg, "`cmpxchg`", `exchanged, `failed),
    (``Rivet.Contract.bsr, "`bsr`", `zero, `found),
    (``Rivet.Contract.stos, "`rep stos`", `empty, `stored),
    (``Rivet.Contract.movs, "`rep movs`", `empty, `moved)]

-- Infer syscall arguments from the register equalities in the contract.
private meta def syscallOperands (scope : ReadBack.Walk) (state : Expr) (contract : Name) (at_ : MessageData) :
    MetaM (Array Expr) := do
  let (args, _, _) ← forallMetaTelescope (← inferType (mkConst contract))
  let some initial ← args.findIdxM? fun arg => return (← inferType arg).isConstOf ``MachineState | unreachable!
  args[initial]!.mvarId!.assign state
  let operands := args.extract 1 initial
  for arg in args.extract (initial + 1) args.size do
    let some (_, lhs, rhs) := (← instantiateMVars (← inferType arg)).eq? | continue
    unless operands.any fun operand => (rhs.find? (· == operand)).isSome do continue
    let walked ← scope.walk lhs
    unless ← isDefEq rhs walked.expr do
      throwError "{at_}, and Rivet reads back{indentExpr lhs}\nas{indentExpr walked.expr}\nwhich is not of the \
        form `{contract}` asks:{indentExpr rhs}"
  operands.mapM instantiateMVars

private meta def contractFor (scope : ReadBack.Walk) (state : Expr) (pc : Nat) (operation : Expr) :
    MetaM (Name × Array Expr) := do
  let args := operation.getAppArgs
  let some ctor := operation.getAppFn.constName?
    | throwError "rivet_step: unrecognized operation {operation}"
  if ctor == ``Op.syscall then
    let at_ := m!"rivet_step: the instruction at 0x{Fetch.hex pc} is `syscall`"
    let modeled := MessageData.joinSep (syscalls.map fun (number, call, _) => m!"`{call}`, {number}") ", "
    let number ← scope.walk (mkApp2 (mkConst ``MachineState.registers) state (mkConst ``Reg.rax))
    let some ⟨_, value⟩ ← getBitVecValue? number.expr
      | throwError "{at_}, and `rax`, the system call's number, is not known: it is{indentExpr number.expr}\n\
          Rivet models only {modeled}."
    let some (_, _, contract, _) := syscalls.find? (·.1 == value.toNat)
      | throwError "{at_}, and `rax` is {value.toNat}: a system call Rivet does not model. It models only {modeled}."
    return (contract, ← syscallOperands scope state contract at_)
  let operationName ← if ctor == ``Op.binary then whnf args[0]! else pure operation.getAppFn
  let some op := operationName.constName? | throwError "rivet_step: unrecognized operation {operation}"
  let name := Name.str `Rivet.Contract op.getString!
  unless (← getEnv).contains name do throwError "rivet_step: unsupported operation {operation}"
  return (name, if ctor == ``Op.binary then args.extract 1 3 else args)

private meta def instantiate (rule : Expr) (explicit : Array Expr) : MetaM (Expr × Array MVarId) := do
  let mut spine ← inferType rule
  let mut args := #[]
  let mut remaining := explicit.toList
  let mut sides := #[]
  while let .forallE name domain body info := spine do
    let argument ← if let some value := domain.getOptParamDefault? then
        whnfD (value.instantiateRev args)
      else if info.isExplicit then
        match remaining with
        | next :: tail =>
          remaining := tail
          pure next
        | [] =>
          let goal ← mkFreshExprMVar (domain.instantiateRev args) .syntheticOpaque name
          sides := sides.push goal.mvarId!
          pure goal
      else mkFreshExprMVar (domain.instantiateRev args)
    args := args.push argument
    spine := body
  return (mkAppN rule args, sides)

-- Abstract continuations before later steps enlarge the local context.
private meta def continuations (proof result : Expr) (goals : Array MVarId) : MetaM (Expr × Expr × Array Expr) := do
  let original ← getLCtx
  let mut symbolic ← getMCtx
  let mut binders := #[]
  let mut arguments := #[]
  for goal in goals do
    let (binder, type, app, argument) ← goal.withContext do
      let locals := (← getLCtx).getFVars.filter fun x => !original.contains x.fvarId!
      let args ← locals.filterM fun x => return !(← x.fvarId!.isLetVar)
      let param := mkFVar (← mkFreshFVarId)
      let type ← instantiateMVars (← goal.getType)
      let name ← if type.isAppOf ``Internal.Reaches || type.isAppOf ``Internal.Walks then pure `rivet_continue else goal.getTag
      return ((name, param), ← mkForallFVars locals type, mkAppN param args, ← mkLambdaFVars locals (mkMVar goal))
    symbolic := { symbolic with eAssignment := symbolic.eAssignment.insert goal app }
    binders := binders.push (binder, type)
    arguments := arguments.push argument
  let (body, _) := instantiateMVarsCore symbolic proof
  let rule := binders.foldr (init := body) fun ((name, param), type) body =>
    .lam name type (body.abstract #[param]) .default
  let type := binders.foldr (init := result) fun ((name, _), domain) body => mkForall name .default domain body
  return (rule, type, arguments)

private meta partial def outcomes (goal : MVarId) (fact : FVarId) : MetaM (Array MVarId) := goal.withContext do
  let type ← whnfR (← fact.getType)
  if type.isAppOf ``Eq then return #[(← substCore goal fact).2]
  unless [``Exists, ``Or, ``And].contains (type.getAppFn.constName?.getD .anonymous) do
    throwError "expected a state equation in the contract postcondition: {type}"
  let mut result := #[]
  for branch in ← goal.cases fact do
    if type.isAppOf ``And then
      branch.mvarId.modifyLCtx (·.setUserName branch.fields[0]!.fvarId! `rivet_fact_path)
    result := result ++ (← outcomes branch.mvarId branch.fields.back!.fvarId!)
  return result

-- Lean caches the continuation rule for each instruction contract.
private meta def sequenceRule (name : Name) : MetaM Expr := do
  let lemmaName := name ++ `_rivet_thenStep
  realizeConst name lemmaName do
    let contract ← getConstInfo name
    let levels := contract.levelParams.map Level.param
    forallTelescope contract.type fun args block => do
      let block ← whnfR block
      unless block.isAppOfArity ``Internal.Reaches 5 do throwError "rivet_step: unexpected contract type {block}"
      forallBoundedTelescope (← inferType (mkConst ``Internal.Reaches)) (some 3) fun outer _ => do
        withLocalDeclD `world (mkConst ``World) fun fresh => do
        let proof := mkAppN (mkConst name levels) args
        let env := block.getArg! 3
        let (world, args, proof) ← if env.isFVar then
            pure (env, args.erase env, proof)
          else
            pure (fresh, args, ← mkAppM ``Internal.Reaches.unconditional #[proof, fresh])
        let outer := outer.push world
        let step := mkAppN (mkConst ``Rivet.Internal.Block.thenStep) #[world, outer[0]!, block.getArg! 0, block.getArg! 1,
          outer[1]!, block.getArg! 2, outer[2]!, proof]
        let rest ← mkFreshExprSyntheticOpaqueMVar (← inferType step).bindingDomain!
        let (locals, goal) ← rest.mvarId!.introN 3 [`rivet_next, `rivet_fact_code, `post]
        let target := mkAppN (mkConst ``Internal.Reaches) (outer.push block.appArg!)
        let (body, type, _) ← continuations (mkApp step rest) target (← outcomes goal locals[2]!)
        let value ← mkLambdaFVars (outer ++ args) body
        addDecl <| .thmDecl {
          name := lemmaName, levelParams := contract.levelParams, type := ← mkForallFVars (outer ++ args) type, value }
  mkConstWithFreshMVarLevels lemmaName

private meta def rewriteFields (goal : MVarId) (fields proofs : Array Expr) : MetaM MVarId := do
  let walks := (← instantiateMVars (← goal.getType)).getAppArgs
  let rest ← mkFreshExprSyntheticOpaqueMVar
    (mkApp (mkAppN (mkConst ``Internal.Walks) walks.pop) (mkAppN (mkConst ``MachineState.mk) fields)) (← goal.getTag)
  goal.assign (mkApp (mkAppN (mkConst ``Internal.Walks.of_fields) (walks ++ fields ++ proofs)) rest)
  return rest.mvarId!

private meta partial def written (goal : MVarId) (ctx : Simp.Context) (simprocs : Simp.SimprocsArray) : MetaM (Array MVarId) :=
    goal.withContext do
  let walks := (← instantiateMVars (← goal.getType)).appFn!
  let state ← whnfR (← goal.getType).appArg!
  if let some #[type, test, inst, yes, no] := if state.isAppOfArity ``ite 5 then some state.getAppArgs else none then
    let (test', _) ← simpCore test ctx simprocs
    let branch (goal : MVarId) (law : Name) (proof chosen : Expr) := do
      let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp walks chosen)
      goal.assign (← mkEqMPR (← mkCongrArg walks (mkApp6 (mkConst law [1]) test inst proof type yes no)) rest)
      written rest.mvarId! ctx simprocs
    if test'.expr.isTrue then return ← branch goal ``ite_eq_left (← mkOfEqTrue (← test'.getProof' test)) yes
    if test'.expr.isFalse then return ← branch goal ``ite_eq_right (← mkOfEqFalse (← test'.getProof' test)) no
    let (left, right) ← goal.byCases test `rivet_fact_path
    let taken ← left.mvarId.withContext do branch left.mvarId ``ite_eq_left (.fvar left.fvarId) yes
    let other ← right.mvarId.withContext do branch right.mvarId ``ite_eq_right (.fvar right.fvarId) no
    return taken ++ other
  let mut cache : Simp.State := {}
  let mut fields := #[]
  let mut proofs := #[]
  for (field, i) in (getStructureFields (← getEnv) ``MachineState).zipIdx do
    let projected := mkApp (mkConst (``MachineState ++ field)) state
    let (result, next) ← simpCore ((← projectCore? state i).getD projected) ctx simprocs (s := cache)
    cache := ReadBack.caches next
    fields := fields.push result.expr
    proofs := proofs.push (← result.getProof)
  return #[← rewriteFields goal fields proofs]

meta initialize stepLemmas : EnvExtension (Std.HashMap Expr Expr) ← registerEnvExtension (pure {}) (asyncMode := .local)

private meta def stepLemma (name : Name) (operands : Array Expr) (operation : Expr) : TacticM Expr := do
  let key := mkAppN (mkConst name) operands
  if let some known := (stepLemmas.getState (← getEnv))[key]? then return known
  let { ctx, simprocs, .. } ← mkSimpContext
    (← `(tactic| simp only [rivet, MachineState.writeRegister, MachineState.writeMemory])) (eraseLocal := false)
  let ctx := ctx.setFailIfUnchanged false
  forallBoundedTelescope (← inferType (mkConst ``Internal.Walks)) (some 5) fun outer _ => do
  forallBoundedTelescope (← inferType (mkConst ``MachineState.mk)) (some 9) fun fields _ => do
  withLocalDeclD `address (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun address => do
  withLocalDeclD `length (mkConst ``Nat) fun length => do
  let state := mkApp (mkAppN (mkConst ``MachineState.mk) fields) (mkApp (mkConst ``ExecutionStatus.running) address)
  let instruction (code : Expr) := mkApp4 (mkConst ``InstructionAt) code address length operation
  let ours := mkApp (mkConst ``MachineState.code) state
  let target := mkApp (mkAppN (mkConst ``Internal.Walks) outer) state
  withLocalDeclD `fetched (instruction outer[0]!) fun fetched => do
  withLocalDeclD `same (← mkEq ours outer[0]!) fun same => do
    let (proof, goals) ← instantiate (← sequenceRule name) (outer.extract 1 5 ++ #[address] ++ operands ++ #[state])
    let mut rest := #[]
    let mut continuing := #[]
    for goal in goals do
      match ← goal.getTag with
      | `location => goal.assign (← mkEqRefl (mkApp (mkConst ``MachineState.status) state))
      | `fetched =>
        unless ← isDefEq (← goal.getType) (instruction ours) do throwError "rivet_step: unexpected instruction {operation}"
        let motive ← withLocalDeclD `code (mkConst ``Code) fun code => mkLambdaFVars #[code] (instruction code)
        goal.assign (← mkEqMPR (← mkCongrArg motive same) fetched)
      | `rivet_continue =>
        let (ids, branch) ← goal.introNP (getIntrosSize (← instantiateMVars (← goal.getType)))
        let next ← branch.withContext do
          let context ← getLCtx
          let some code := ids.find? (fun id => (context.get! id).userName == `rivet_fact_code) | unreachable!
          let next ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! (← whnfR (← instantiateMVars (← branch.getType))).appArg!)
          branch.assign (mkApp next (← mkEqTrans (.fvar code) same))
          next.mvarId!.tryClear code
        continuing := continuing ++ (← written next ctx simprocs)
      | tag =>
        let type ← instantiateMVars (← goal.getType)
        if let some (_, lhs, rhs) := type.eq? then
          if !type.hasFVar && !type.hasMVar then
            if ← isDefEq (← whnfD lhs) rhs then
              goal.assign (← mkEqRefl rhs)
              continue
        if let some left := (← simpTarget goal ctx simprocs).1 then
          left.setTag tag
          rest := rest.push left
    let (rule, _, _) ← continuations proof target.appArg! (rest ++ continuing)
    let value ← lambdaBoundedTelescope rule (rest.size + continuing.size) fun premises body =>
      mkLambdaFVars (outer ++ fields ++ #[address, length, fetched] ++ premises ++ #[same]) body
    let value ← instantiateMVars value
    let type ← lambdaBoundedTelescope value (outer.size + fields.size + 3 + rest.size + continuing.size) fun all _ => do
      mkForallFVars all (mkApp (mkAppN (mkConst ``Internal.Walks) (all.extract 0 5))
        (mkApp (mkAppN (mkConst ``MachineState.mk) (all.extract 5 14)) (mkApp state.appArg!.appFn! all[14]!)))
    let known ← mkAuxTheorem type value (zetaDelta := true)
    modifyEnv (stepLemmas.modifyState · (·.insert key known))
    return known

meta def noAddress (tactic : String) (state : Expr) : MetaM MessageData := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    for (_, part) in ← ReadBack.parts decl.toExpr decl.type do
      let some (_, lhs, rhs) := part.eq? | continue
      unless lhs.isAppOfArity ``MachineState.status 1 && lhs.appArg! == state do continue
      if rhs.isAppOfArity ``ExecutionStatus.exited 1 then
        return m!"{tactic}: the program has exited:{indentExpr part}\nNothing runs after that. End the block: \
          `exact Block.done`."
      if rhs.isConstOf ``ExecutionStatus.fault then
        return m!"{tactic}: `{state}` has faulted. No instruction can run. Check the block's postcondition."
      let some address := rhs.app1? ``ExecutionStatus.running | continue
      return m!"{tactic}: I could not evaluate the address{indentExpr address}\n\
        Prove `{state}.status = .running <concrete address>` before stepping."
  for decl in ← getLCtx do
    if let some (t, _, _) := decl.type.app3? ``MachineState.SameExcept then
      if t == state then
        return m!"{tactic}: I could not find a running address for `{state}` after the call. \
          Expose the endpoint in the block's postcondition, for example with `Effect.endingAt`."
  return m!"{tactic}: no hypothesis `{state}.status = .running <address>`"

private meta def currentPc (state : Expr) : TacticM (Option (Expr × Nat × Expr)) := do
  if let some found ← findPc? state then return found
  let w ← ReadBack.Walk.make (← getMainGoal)
  let status := mkApp (mkConst ``MachineState.status) state
  let result ← w.walk status
  let some address := result.expr.app1? ``ExecutionStatus.running | return none
  let some pc ← Fetch.addressValue? address | return none
  return some (address, pc, ← result.getProof' status)

private meta partial def testsAgain (tail test : Expr) : Bool :=
  tail.isAppOfArity ``ite 5 && (tail.getArg! 1 == test || testsAgain tail.appArg! test)

private meta partial def dedupe (e : Expr) (excluded : List (Expr × Expr) := []) : MetaM Simp.Result := do
  let_expr ite _ test _ yes no := e | return { expr := e }
  if let some (_, h) := excluded.find? (·.1 == test) then
    let proof ← mkAppOptM ``ite_eq_right #[test, e.getArg! 2, h, e.getArg! 0, yes, no]
    return ← ({ expr := no, proof? := some proof } : Simp.Result).mkEqTrans (← dedupe no excluded)
  unless testsAgain no test do
    return ← Simp.mkCongrArg e.appFn! (← dedupe no excluded)
  withLocalDeclD `h (mkNot test) fun h => do
    let rest ← dedupe no ((test, h) :: excluded)
    let some proof := rest.proof? | return { expr := e }
    let same := Lean.mkLambda `_ .default test (← mkEqRefl yes)
    let congr ← mkAppOptM ``ite_congr #[e.getArg! 0, test, test, yes, no, yes, rest.expr,
      e.getArg! 2, e.getArg! 2, ← mkEqRefl test, same, ← mkLambdaFVars #[h] proof]
    return { expr := mkApp e.appFn! rest.expr, proof? := some congr }

private meta def dropStates (goal : MVarId) (history : ReadBack.History) : MetaM MVarId := goal.withContext do
  let mut owners : Std.HashMap FVarId FVarId := {}
  for (field, _, proof) in history.equations.toArray do
    owners := owners.insert proof.fvarId! field.appArg!.fvarId!
  for (memory, _, proof) in history.stores.toArray do
    if history.instructions.contains (.fvar memory) then owners := owners.insert proof.fvarId! memory
  let mut notes : Std.HashMap FVarId (Array LocalDecl) := {}
  let mut used := collectFVars {} (← instantiateMVars (← goal.getType))
  let mut subjects := #[]
  for decl in ← getLCtx do
    if (annotation? `Rivet.Step.state decl.type).isSome || history.instructions.contains decl.toExpr then
      subjects := subjects.push decl.fvarId
      continue
    let owner := (decl.type.app3? ``StoredBy).bind (·.1.fvarId?) <|> owners[decl.fvarId]?
    if let some subject := owner then
      notes := notes.insert subject ((notes[subject]?.getD #[]).push decl)
    else
      used := collectFVars used (← instantiateMVars decl.type)
      if let some value := decl.value? then used := collectFVars used (← instantiateMVars value)
  let mut remaining := subjects
  repeat
    let mut unused := #[]
    for subject in remaining.reverse do
      let facts := notes[subject]?.getD #[]
      if used.fvarSet.contains subject || facts.any (fun d => used.fvarSet.contains d.fvarId) then
        used := collectFVars used (← instantiateMVars (← subject.getType))
        for fact in facts do used := collectFVars used (← instantiateMVars fact.type)
      else
        unused := unused.push subject
    if unused.size == remaining.size then break
    remaining := unused
  let drop := remaining.flatMap fun subject =>
    #[subject] ++ (notes[subject]?.getD #[]).map (·.fvarId)
  ReadBack.clearFacts goal drop

-- Read back only the entries an instruction wrote. The rest of the register file already is.
private meta def readFile (w : ReadBack.Walk) (before after : Expr) : MetaM Simp.Result :=
  lambdaTelescope after fun args body => do
    let untouched := mkApp before args[0]!
    let mut rest := body
    let mut writes := #[]
    while rest.isAppOfArity ``ite 5 && rest != untouched do
      writes := writes.push (rest.appFn!.appFn!, ← w.walk (rest.getArg! 3))
      rest := rest.appArg!
    unless rest == untouched do throwError "rivet_step: expected the preceding register file at the end of{indentExpr after}"
    let mut value : Simp.Result := { expr := untouched.headBeta }
    for (test, written) in writes.reverse do
      value ← Simp.mkCongr (← Simp.mkCongrArg test written) value
    value ← value.mkEqTrans (← dedupe value.expr)
    return { expr := ← mkLambdaFVars args value.expr, proof? := some (← mkAppM ``funext #[← mkLambdaFVars args (← value.getProof)]) }

-- Name each store so later facts can share its memory expression.
private meta def nameMemory (goal : MVarId) (value : Expr) (pc : Nat) (operation : Expr) : MetaM (MVarId × Expr × Expr) := goal.withContext do
  let lctx ← getLCtx
  let name (i : Nat) := Name.mkSimple s!"m{i.toSubscriptString}"
  let mut i := 1
  while lctx.usesUserName (name i) || lctx.usesUserName ((name i).appendAfter "_def") do i := i + 1
  let goal ← goal.assertExt (name i) (mkConst ``Memory) value ((name i).appendAfter "_def")
  let (memory, goal) ← goal.intro1P
  let (definition, goal) ← goal.intro1P
  goal.withContext do
    let proof := mkApp3 (mkConst ``StoredBy.intro) (.fvar memory) (mkNatLit pc) operation
    let marker : Hypothesis := { userName := ← mkFreshUserName `mark, type := ← inferType proof, value := proof, kind := .implDetail }
    return ((← goal.assertHypotheses #[marker]).2, .fvar memory, ← mkEqSymm (.fvar definition))

-- Roll back partial progress unless the tactic closes the goal.
meta def closes (tactic : TSyntax `tactic) (goal : MVarId) : TacticM Bool := do
  return (← observing? do
    setGoals [goal]
    withoutRecover (evalTactic tactic)
    unless (← getGoals).isEmpty do failure).isSome

-- Permission checks must succeed during the step.
private meta def permit (scope : ReadBack.Walk) (pc : Nat) (tag : Name) (goal : MVarId) (asked : Expr) :
    TacticM Unit := goal.withContext do
  let at_ := m!"the instruction at 0x{Fetch.hex pc}"
  let walked ← scope.walk asked
  let_expr permits kernel test pointer size := walked.expr
    | throwError "rivet_step: the access `{tag}` of {at_} reads back as{indentExpr walked.expr}"
  let granted (proof : Expr) := do goal.assign (← mkEqTrans (← walked.getProof) proof)
  if (← getNatValue? size) == some 0 then
    return ← granted (mkApp3 (mkConst ``Internal.permits_zero) kernel test pointer)
  let known ← scope.places
  let places ← scope.placements pointer size
  let some (first, _) := places[0]?
    | throwError "rivet_step: the access `{tag}` of {at_} could not be placed. Prove its placement before this step, \
        from one you have (`placed.subrange`) or from its two bounds:\
        {indentExpr (mkApp3 (mkConst ``Region.Has) (mkConst `r) pointer size)}\nfor the region `r` it lies in; \
        `r.Has p r.length` places every part of `r`. {← Places.nearby known pointer}{MessageData.joinSep (← scope.notes asked pointer).toList ""}"
  for (region, placed) in places do
    let some holds ← scope.all? kernel region test | continue
    return ← granted (mkApp7 (mkConst ``Kernel.All.permits) kernel region test pointer size holds placed)
  throwError "rivet_step: the kernel is not known to allow the access `{tag}` of {at_}: nothing says\
    {indentExpr (mkApp3 (mkConst ``Kernel.All) kernel first test)}"

private meta partial def permitAll (scope : ReadBack.Walk) (pc : Nat) (tag : Name) (type : Expr) :
    TacticM (Option Expr) := do
  if let some (left, right) := type.and? then
    let (some first, some second) := (← permitAll scope pc tag left, ← permitAll scope pc tag right) | return none
    return mkApp4 (mkConst ``And.intro) left right first second
  let some (_, asked, granted) := type.eq? | return none
  unless asked.isAppOfArity ``permits 4 && granted.isConstOf ``Bool.true do return none
  let goal ← mkFreshExprMVar type
  permit scope pc tag goal.mvarId! asked
  return goal

private meta def discharge (scope : ReadBack.Walk) (pc : Nat) (goal : MVarId) : TacticM (Option MVarId) := do
  let tag ← goal.getTag
  let type ← instantiateMVars (← goal.getType)
  unless type.hasFVar || type.hasMVar do
    if let some (_, lhs, rhs) := type.eq? then
      if ← isDefEq (← whnfD lhs) rhs then
        goal.assign (← mkEqRefl rhs)
        return none
  if let some proof ← permitAll scope pc tag type then
    goal.assign proof
    return none
  let (some reduced, _) ← simpTarget goal scope.context scope.reductions | return none
  let plain (g : MVarId) : TacticM Bool := do
    if (← withReducible (observing? g.applyRfl)).isSome || (← withReducible g.assumptionCore) then return true
    return ← closes (← `(tactic| decide)) g
  if ← plain reduced then return none
  let some named ← scope.readBack reduced | return none
  named.setTag tag
  if ← plain named then return none
  let shown ← named.withContext do instantiateMVars (← named.getType)
  let found ← named.withContext do
    for (source, part) in scope.fields do
      let result ← scope.walk part
      unless ← Places.same result.expr shown do continue
      named.assign (← match result.proof? with
        | some equal => mkEqMP equal source
        | none => mkExpectedTypeHint source shown)
      return true
    return false
  if found then return none
  if let some proof ← named.withContext (permitAll scope pc tag shown) then
    named.assign proof
    return none
  return some named

private meta def closeStep (root : MVarId) (goals : Array MVarId) : MetaM Unit := root.withContext do
  let (rule, type, arguments) ← continuations (mkMVar root) (← root.getType) goals
  let rule ← mkAuxTheorem type rule (zetaDelta := true) (kind? := some `walk) (cache := false)
  root.assign (mkAppN rule arguments)

private meta def enter (goal : MVarId) : TacticM MVarId := goal.withContext do
  let state ← currentState goal
  let args := (← whnfR (← instantiateMVars (← goal.getType))).getAppArgs
  let some (written, pc, location) ← currentPc state | throwError (← noAddress "rivet_step" state)
  let equations := (← ReadBack.History.read).equations
  let mut fields := #[]
  let mut proofs := #[]
  for field in (getStructureFields (← getEnv) ``MachineState).pop do
    let read := mkApp (mkConst (``MachineState ++ field)) state
    let (value, proof) ← equations[read]?.getDM (return (read, ← mkEqRefl read))
    fields := fields.push value
    proofs := proofs.push proof
  -- Keep the program counter literal across steps, including at a named entry point.
  let address := if (← getBitVecValue? written).isSome then written else toExpr (BitVec.ofNat 64 pc)
  let running := mkApp (mkConst ``ExecutionStatus.running) address
  let status := mkApp (mkConst ``MachineState.status) state
  let code := mkApp (mkConst ``MachineState.code) state
  let (root, same) ← equations[code]?.getDM (return (code, ← mkEqRefl code))
  let walk ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Internal.Walks) (#[root] ++ args)) (← goal.getTag)
  goal.assign (mkApp walk same)
  rewriteFields walk.mvarId! (fields.push running) (proofs.push (← mkExpectedTypeHint location (← mkEq status running)))

private meta def leave (goal : MVarId) (named? : Option Name) : MetaM MVarId := goal.withContext do
  let args := (← instantiateMVars (← goal.getType)).getAppArgs
  let fields := (getStructureFields (← getEnv) ``MachineState).push `code
  let signature ← withLocalDeclD (← named?.getDM (mkFreshUserName `s)) (mkAnnotation `Rivet.Step.state (mkConst ``MachineState)) fun next => do
    let mut target := mkApp (mkAppN (mkConst ``Internal.Reaches) (args.extract 1 5)) next
    for (field, value) in (fields.zip (args[5]!.getAppArgs.push args[0]!)).reverse do
      let name ← match named? with
        | some state => pure (state.appendAfter s!"_{field}")
        | none => mkFreshUserName `h
      target := mkForall name .default (← mkEq (mkApp (mkConst (``MachineState ++ field)) next) value) target
    mkForallFVars #[next] target
  let rest ← mkFreshExprSyntheticOpaqueMVar signature (← goal.getTag)
  goal.assign (mkApp (mkAppN (mkConst ``Internal.Walks.name) args) rest)
  let (_, next) ← rest.mvarId!.introNP (fields.size + 1)
  dropStates next (← next.withContext ReadBack.History.read)

end Step

syntax (name := rivetStep) "rivet_step" (" as " ident)? (" if " ident)? : tactic

open Step in
private meta def Step.run (scope : ReadBack.Walk) (goal : MVarId) (named? condition? : Option Name)
    (target? : Option Nat := none) (advanced := false) : TacticM (Array MVarId × Array MVarId) := goal.withContext do
  setGoals [goal]
  let tag ← goal.getTag
  let args := (← instantiateMVars (← goal.getType)).getAppArgs
  let state := args[5]!
  let before := state.getAppArgs
  let address := before[9]!.appArg!
  let some pc ← Fetch.addressValue? address | unreachable!
  reporting m!"rivet_step, at the instruction at 0x{Fetch.hex pc}" do
  let (operation, length, instructionProof) ← try fetch scope args[0]!.appArg! address pc catch error =>
    let some target := target? | throw error
    throwError "{error.toMessageData}\nThe requested endpoint was 0x{Fetch.hex target}."
  let (name, operands) ← contractFor scope state pc operation
  let branch? := branches.find? (·.1 == name)
  let call? : Option (String × Name) := syscalls.findSome? fun (_, call, contract, tag?) =>
    if contract == name then tag?.map (call, ·) else none
  let splitHint (yes no : Name) :=
    let before := if advanced then m!"`rivet_step to 0x{Fetch.hex pc}`, then " else m!""
    let step := match named?, target? with
      | some name, none => m!"`rivet_step as {name} if h`"
      | _, _ => m!"`rivet_step if h`"
    m!"Use {before}{step}. The cases are `{yes}` and `{no}`."
  if let (some (call, tag), none) := (call?, condition?) then
    throwError "rivet_step: the `{call}` syscall at 0x{Fetch.hex pc} may fail.\n{splitHint tag `failed}"
  if let some condition := condition? then
    unless branch?.isSome || call?.isSome do
      throwError "rivet_step: `{operation}` at 0x{Fetch.hex pc} does not branch. Remove `if {condition}`."
  let rule ← stepLemma name operands operation
  let (proof, goals) ← instantiate rule (args.pop ++ before.pop ++ #[address, length, instructionProof])
  let mut unsolved : Array MVarId := #[]
  let mut outcomes := #[]
  for side in goals do
    if (← side.getTag) == `rivet_continue then outcomes := outcomes.push side
    else if let some remaining ← discharge scope pc side then unsolved := unsolved.push remaining
  goal.assign proof
  if let (some (_, what, yes, no), none) := (branch?, condition?) then
    if let #[taken, other] := outcomes then
      let test := (← instantiateMVars (← taken.getType)).bindingDomain!
      let walked ← scope.walk test
      if walked.expr.isTrue then
        let absurd ← other.introN 1
        absurd.2.withContext do
          absurd.2.assign (← mkAbsurd (← absurd.2.getType) (← mkOfEqTrue (← walked.getProof' test)) (.fvar absurd.1[0]!))
        outcomes := #[taken]
      else if walked.expr.isFalse then
        let absurd ← taken.introN 1
        absurd.2.withContext do
          absurd.2.assign (← mkAbsurd (← absurd.2.getType) (.fvar absurd.1[0]!) (← mkOfEqFalse (← walked.getProof' test)))
        outcomes := #[other]
      else
        throwError "rivet_step: the instruction at 0x{Fetch.hex pc} is {what}, and its condition is not \
          decided:{indentExpr walked.expr}\n{splitHint yes no}"
  let finished ← outcomes.mapIdxM fun i outcome => do
    let (locals, goal) ← outcome.introNP (getIntrosSize (← instantiateMVars (← outcome.getType)))
    goal.setTag <| match branch?, call?, condition? with
      | some (_, _, yes, no), _, some _ => if i == 0 then yes else no
      | _, some (_, tag), _ => if i == 0 then tag else `failed
      | _, _, _ => tag
    let goal ← match locals.back? with
      | none => pure goal
      | some path => goal.withContext do
        unless ← isProp (← path.getType) do return goal
        let some condition := condition? | goal.clear path
        let type ← instantiateMVars (← path.getType)
        let result ← scope.walk type
        let goal ← goal.assert condition result.expr (← mkEqMP (← result.getProof' type) (.fvar path))
        (← goal.intro1P).2.clear path
    goal.withContext do
      let after := (← instantiateMVars (← goal.getType)).appArg!.getAppArgs
      let mut fields := #[]
      let mut proofs := #[]
      for old in before, new in after, i in [0:after.size] do
        if old == new then
          fields := fields.push new
          proofs := proofs.push (← mkEqRefl new)
        else
          let result ← if i < 2 then readFile scope old new else scope.walk new
          fields := fields.push result.expr
          proofs := proofs.push (← result.getProof)
      let mut goal := goal
      if before[6]! != after[6]! && fields[6]!.isAppOfArity ``Memory.storeBytes 4 then
        let (next, memory, stored) ← nameMemory goal fields[6]! pc operation
        goal := next
        proofs ← next.withContext do return proofs.set! 6 (← mkEqTrans proofs[6]! stored)
        fields := fields.set! 6 memory
      goal.withContext <| rewriteFields goal fields proofs
  return (finished, unsolved)

@[tactic rivetStep] meta def Step.evalRivetStep : Tactic := fun stx => withMainContext do
  let name? (arg : Syntax) := if arg.getNumArgs > 0 then some arg[1].getId else none
  let goal ← getMainGoal
  let pending := (← getGoals).tail
  let walk ← enter goal
  let (outcomes, unsolved) ← run (← ReadBack.Walk.make walk) walk (name? stx[1]) (name? stx[2])
  setGoals ((← outcomes.mapM (leave · (name? stx[1]))).toList ++ unsolved.toList ++ pending)

syntax (name := rivetStepTo) "rivet_step" &" to " term (" as " ident)? : tactic

open Step in
@[tactic rivetStepTo] meta def Step.evalRivetStepTo : Tactic := fun stx => withMainContext <| reporting m!"rivet_step to {stx[2]}" do
  let some target ← Fetch.addressValue? (← withoutRecover <| Term.elabTermAndSynthesize stx[2] (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    | throwError "rivet_step to: expected a concrete address, could not evaluate `{stx[2]}`"
  let named? := if stx[3].getNumArgs > 0 then some stx[3][1].getId else none
  let goal ← getMainGoal
  let pending := (← getGoals).tail
  let state ← currentState goal
  let some (_, pc, _) ← currentPc state | throwError (← noAddress "rivet_step to" state)
  if pc == target then
    if named?.isSome then throwError "rivet_step to: the block is already at 0x{Fetch.hex target}, so no step is named"
    return
  let mut walk ← enter goal
  let mut scope ← ReadBack.Walk.make walk
  let mut left := #[]
  let mut advanced := false
  repeat
    let (outcomes, unsolved) ← run scope walk named? none (some target) advanced
    left := left ++ unsolved
    walk := outcomes[0]!
    advanced := true
    let status := (← instantiateMVars (← walk.getType)).appArg!.appArg!
    let pc? ← walk.withContext do (status.app1? ``ExecutionStatus.running).bindM (Fetch.addressValue? ·)
    if pc? == some target then break
    if pc?.isNone then
      let goal ← leave walk none
      throwError ← goal.withContext do noAddress "rivet_step to" (← currentState goal)
    scope ← ReadBack.Walk.make walk (prior? := some scope)
  let goals := #[← leave walk named?] ++ left
  closeStep goal goals
  setGoals (goals.toList ++ pending)

end Rivet.Internal
end
