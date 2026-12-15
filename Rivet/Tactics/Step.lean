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
-- `rivet_step`: executes one instruction of a `Block` goal through its contract.

public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

-- Lean's recursion and heartbeat limits stop a tactic wherever they are reached, and nothing in
-- Rivet catches them on the way. Each tactic says, as they pass, what it was doing.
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
  unless type.isAppOfArity ``Internal.Reaches 4 do
    throwError "{tactic}: goal is not a `Block`"
  return type

namespace Step

private meta def currentState (goal : MVarId) : MetaM Expr := do
  let state := (← blockGoal "rivet_step" goal).getArg! 3
  unless state.isFVar do throwError "rivet_step: the current state must be a variable"
  return state

-- The instruction at the address, decoded from the code a hypothesis says a state of the same code
-- holds: every step and nested block since has kept it.
private meta def fetch (scope : ReadBack.Walk) (state address : Expr) (pc : Nat) : MetaM (Expr × Expr) := do
  let mut failures := #[]
  for (code, holds) in ← scope.held state do
    match ← Fetch.prove code pc scope.page with
    | .ok (op, length, fetched) =>
      return (op, mkApp7 (mkConst ``Internal.MachineState.Holds.fetch) state code address length op holds fetched)
    | .error message => failures := failures.push (code, message)
  match failures with
  | #[] =>
    let start := ((← scope.walk (mkApp (mkConst ``MachineState.code) state)).expr.app1? ``MachineState.code).getD state
    throwError "rivet_step: no hypothesis says what code `{start}` holds. State it: `(loaded : {start}.Holds code)`, \
      or for a whole program `(starts : Starts file layout args env stack {start})`."
  | #[(_, message)] => throwError message
  | _ => throwError MessageData.joinSep (failures.toList.map fun (code, message) => m!"{message}, in the code{indentExpr code}") "\n"

-- The system calls Rivet models: the number, the name, the contract, and, for one that may fail, the
-- tag of the goal where it succeeds.
meta def syscalls : List (Nat × String × Name × Option Name) :=
  [(0, "read", ``Rivet.Contract.sysRead, some `read), (1, "write", ``Rivet.Contract.sysWrite, some `written),
    (2, "open", ``Rivet.Contract.sysOpen, some `opened), (3, "close", ``Rivet.Contract.sysClose, some `closed),
    (8, "lseek", ``Rivet.Contract.sysLseek, some `sought), (9, "mmap", ``Rivet.Contract.sysMmap, some `mapped),
    (10, "mprotect", ``Rivet.Contract.sysMprotect, some `reprotected),
    (11, "munmap", ``Rivet.Contract.sysMunmap, some `unmapped), (12, "brk", ``Rivet.Contract.sysBrk, some `moved),
    (16, "ioctl", ``Rivet.Contract.sysIoctl, some `ioctl),
    (19, "readv", ``Rivet.Contract.sysReadv, some `read), (20, "writev", ``Rivet.Contract.sysWritev, some `written),
    (158, "arch_prctl", ``Rivet.Contract.sysArchPrctl, none),
    (204, "sched_getaffinity", ``Rivet.Contract.sysSchedGetaffinity, some `affinity),
    (218, "set_tid_address", ``Rivet.Contract.sysSetTidAddress, none),
    (228, "clock_gettime", ``Rivet.Contract.sysClockGettime, none),
    (231, "exit_group", ``Rivet.Contract.sysExitGroup, none)]

-- The instructions whose contract ends in `if c then … else …`: what each is, and the tags of the
-- goals where `c` holds and where it does not.
meta def branches : List (Name × String × Name × Name) :=
  [(``Rivet.Contract.jcc, "a conditional jump", `taken, `fallthrough),
    (``Rivet.Contract.cmpxchg, "`cmpxchg`", `exchanged, `failed),
    (``Rivet.Contract.bsr, "`bsr`", `zero, `found),
    (``Rivet.Contract.stos, "`rep stos`", `empty, `stored),
    (``Rivet.Contract.movs, "`rep movs`", `empty, `moved)]

-- A system call's operands, the contract's arguments between its address and its state: each is what
-- the model computes from the state, the left side of one of the contract's hypotheses, read back.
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
  -- A system call's contract is chosen by its number, `rax` read back.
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

-- Instantiate domains as they are needed, including optional defaults such as an operand’s width.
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

-- Abstract the continuation goals while their binders enclose only the current proof.
private meta def continuations (proof result : Expr) (goals : Array MVarId) : MetaM (Expr × Expr × Array Expr) := do
  let original ← getLCtx
  let mut symbolic ← getMCtx
  let mut binders := #[]
  let mut arguments := #[]
  for goal in goals do
    let (param, type, app, argument) ← goal.withContext do
      let locals := (← getLCtx).getFVars.filter fun x => !original.contains x.fvarId!
      let args ← locals.filterM fun x => return !(← x.fvarId!.isLetVar)
      let param := mkFVar (← mkFreshFVarId)
      return (param, ← mkForallFVars locals (← goal.getType), mkAppN param args,
        ← mkLambdaFVars locals (mkMVar goal))
    symbolic := { symbolic with eAssignment := symbolic.eAssignment.insert goal app }
    binders := binders.push (param, type)
    arguments := arguments.push argument
  let (body, _) := instantiateMVarsCore symbolic proof
  let rule := binders.foldr (init := body) fun (param, type) body =>
    .lam `rivet_continue type (body.abstract #[param]) .default
  let type := binders.foldr (init := result) fun (_, domain) body => mkForall `rivet_continue .default domain body
  return (rule, type, arguments)

-- Eliminate a contract's postcondition once, when building its continuation rule.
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

-- Each contract has one continuation rule, shared across uses by Lean's realizations.
private meta def sequenceRule (name : Name) : MetaM Expr := do
  let lemmaName := name ++ `_rivet_thenStep
  realizeConst name lemmaName do
    let contract ← getConstInfo name
    let levels := contract.levelParams.map Level.param
    forallTelescope contract.type fun args block => do
      let block ← whnfR block
      unless block.isAppOfArity ``Internal.Reaches 4 do throwError "rivet_step: unexpected contract type {block}"
      forallBoundedTelescope (← inferType (mkConst ``Internal.Reaches)) (some 3) fun outer _ => do
        let step := mkAppN (mkConst ``Rivet.Internal.Block.thenStep) #[outer[0]!, block.getArg! 0, block.getArg! 1,
          outer[1]!, block.getArg! 2, outer[2]!, mkAppN (mkConst name levels) args]
        let rest ← mkFreshExprSyntheticOpaqueMVar (← inferType step).bindingDomain!
        let (locals, goal) ← rest.mvarId!.introN 3 [`rivet_next, `rivet_fact_code, `post]
        let target := mkAppN (mkConst ``Internal.Reaches) (outer.push block.appArg!)
        let (body, type, _) ← continuations (mkApp step rest) target (← outcomes goal locals[2]!)
        let value ← mkLambdaFVars (outer ++ args) body
        addDecl <| .thmDecl {
          name := lemmaName, levelParams := contract.levelParams, type := ← mkForallFVars (outer ++ args) type, value }
  mkConstWithFreshMVarLevels lemmaName

-- Why the block's address is not known: no status, one that is not a literal, as after `ret` or an
-- indirect `jmp` or `call`, or the program has exited.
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

private meta def dropStates (goal : MVarId) (history : ReadBack.History) (replaced : Array FVarId) : MetaM MVarId := goal.withContext do
  let mut owners : Std.HashMap FVarId FVarId := {}
  for (field, _, proof) in history.equations.toArray do
    owners := owners.insert proof.fvarId! field.appArg!.fvarId!
  for (memory, _, proof) in history.stores.toArray do
    if history.instructions.contains (.fvar memory) then owners := owners.insert proof.fvarId! memory
  let mut notes : Std.HashMap FVarId (Array LocalDecl) := {}
  let mut used := collectFVars {} (← instantiateMVars (← goal.getType))
  let mut subjects := #[]
  for decl in ← getLCtx do
    if replaced.contains decl.fvarId || (annotation? `Rivet.Step.state decl.type).isSome || history.instructions.contains decl.toExpr then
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

private meta def checkpoint (w : ReadBack.Walk) (old lhs rhs : Expr) : MetaM Simp.Result := do
  let inherited := mkApp lhs.getAppFn old
  let previous := w.history.equations[inherited]?
  let result : Simp.Result ← if rhs == inherited then
      pure <| previous.map (fun (v, h) => { expr := v, proof? := some h }) |>.getD { expr := rhs }
    else if rhs.isLambda then
      lambdaTelescope rhs fun args body => do
        let mut rest := body
        let mut writes := #[]
        while rest.isAppOfArity ``ite 5 do
          let value ← w.walk (rest.getArg! 3)
          writes := writes.push (rest.appFn!.appFn!, value)
          rest := rest.appArg!
        unless rest == mkApp inherited args[0]! do
          throwError "rivet_step: expected the preceding register file at the end of{indentExpr rhs}"
        let mut value : Simp.Result := { expr := rest }
        if let some (chain, equation) := previous then
          value := { expr := chain.beta args, proof? := some (← mkCongrFun equation args[0]!) }
        for (test, written) in writes.reverse do
          value ← Simp.mkCongr (← Simp.mkCongrArg test written) value
        value ← value.mkEqTrans (← dedupe value.expr)
        return { expr := ← mkLambdaFVars args value.expr, proof? := some (← mkAppM ``funext #[← mkLambdaFVars args (← value.getProof' body)]) }
    else w.walk rhs
  if (← ReadBack.isStepState old) && ReadBack.mentions result.expr (· == old.fvarId!) then
    throwError "rivet_step: cannot state `{lhs}` without the earlier state `{old}`: {indentExpr result.expr}"
  return result

-- A store's result becomes a variable `mₙ`, defined over the block’s start and earlier memories and
-- placed before the new state, so later facts mention the name instead of repeating the stores.
private meta def nameMemory (goal : MVarId) (pc : Nat) (operation : Expr) : MetaM MVarId := goal.withContext do
  let lctx ← getLCtx
  let some fact := lctx.findFromUserName? `rivet_fact_memory | return goal
  let some (_, _, value) := (← instantiateMVars fact.type).eq? | return goal
  unless value.isAppOfArity ``Memory.storeBytes 4 do return goal
  let some next := lctx.findFromUserName? `rivet_next | return goal
  let name (i : Nat) := Name.mkSimple s!"m{i.toSubscriptString}"
  let mut i := 1
  while lctx.usesUserName (name i) || lctx.usesUserName ((name i).appendAfter "_def") do i := i + 1
  let (reverted, goal) ← goal.revert #[next.fvarId]
  let goal ← goal.assertExt (name i) (mkConst ``Memory) value ((name i).appendAfter "_def")
  let (memory, goal) ← goal.intro1P
  let (definition, goal) ← goal.intro1P
  let goal ← goal.withContext do
    let proof := mkApp3 (mkConst ``StoredBy.intro) (.fvar memory) (mkNatLit pc) operation
    let marker : Hypothesis := { userName := ← mkFreshUserName `mark, type := ← inferType proof, value := proof, kind := .implDetail }
    return (← goal.assertHypotheses #[marker]).2
  let (_, goal) ← goal.introNP reverted.size
  goal.withContext do
    let fact ← getFVarFromUserName `rivet_fact_memory
    let result ← goal.replace fact.fvarId! (← mkEqTrans fact (← mkEqSymm (.fvar definition)))
    return result.mvarId

-- Whether the tactic closes the goal. If it does not, nothing it did is kept.
meta def closes (tactic : TSyntax `tactic) (goal : MVarId) : TacticM Bool := do
  return (← observing? do
    setGoals [goal]
    withoutRecover (evalTactic tactic)
    unless (← getGoals).isEmpty do failure).isSome

-- `permits kernel test pointer size = true`, read back: a place of the access in a region the kernel
-- allows the test. It is never left open.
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
    let some holds ← Places.all? known kernel region test | continue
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

-- Register access obligations follow directly from the spelling lemmas.
private meta def registerAccess? (type : Expr) : Option Expr := do
  let some (_, lhs, rhs) := type.eq? | none
  guard (rhs.isConstOf ``Bool.true)
  let read := lhs.isAppOfArity ``MachineState.canRead 2
  guard (read || lhs.isAppOfArity ``MachineState.canWrite 2)
  let state := lhs.getArg! 0
  let lemma ← match lhs.appArg!.getAppFn.constName? with
    | some ``Operand.reg8 => some (if read then ``Internal.MachineState.canRead_reg8 else ``Internal.MachineState.canWrite_reg8)
    | some ``Operand.reg16 => some (if read then ``Internal.MachineState.canRead_reg16 else ``Internal.MachineState.canWrite_reg16)
    | some ``Operand.reg32 => some (if read then ``Internal.MachineState.canRead_reg32 else ``Internal.MachineState.canWrite_reg32)
    | some ``Operand.reg64 => some (if read then ``Internal.MachineState.canRead_reg64 else ``Internal.MachineState.canWrite_reg64)
    | some ``Operand.immediate => if read then some ``Internal.MachineState.canRead_immediate else none
    | _ => none
  return mkApp2 (mkConst lemma) state lhs.appArg!.appArg!

private meta def discharge (scope : ReadBack.Walk) (pc : Nat) (goal : MVarId) : TacticM (Option MVarId) := do
  let tag ← goal.getTag
  let type ← instantiateMVars (← goal.getType)
  if let some proof := registerAccess? type then
    goal.assign proof
    return none
  -- Width and validity checks usually depend only on the decoded operands.
  unless type.hasFVar || type.hasMVar do
    if let some (_, lhs, rhs) := type.eq? then
      if ← isDefEq (← whnfD lhs) rhs then
        goal.assign (← mkEqRefl rhs)
        return none
  let (some reduced, _) ← simpTarget goal scope.context scope.reductions | return none
  let asked ← reduced.withContext do
    let some (_, lhs, _) := (← instantiateMVars (← reduced.getType)).eq? | return none
    return if lhs.isAppOfArity ``permits 4 then some lhs else none
  if let some asked := asked then
    permit scope pc tag reduced asked
    return none
  let plain (g : MVarId) : TacticM Bool := do
    if (← withReducible (observing? g.applyRfl)).isSome || (← withReducible g.assumptionCore) then return true
    return ← closes (← `(tactic| decide)) g
  if ← plain reduced then return none
  let some named ← scope.readBack reduced | return none
  named.setTag tag
  if ← plain named then return none
  let shown ← named.withContext do instantiateMVars (← named.getType)
  -- A part of a hypothesis, read back as this is.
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
  let rule ← mkAuxTheorem type (Lean.ShareCommon.shareCommon rule) (kind? := some `walk) (cache := false)
  root.assign (mkAppN rule arguments)

end Step

syntax (name := rivetStep) "rivet_step" (" as " ident)? (" if " ident)? : tactic

private meta def Step.writeTheorems : MetaM SimpTheorems :=
  #[``MachineState.writeRegister, ``MachineState.writeMemory, ``Width.bits].foldlM SimpTheorems.addDeclToUnfold {}

open Step in
private meta def Step.run (scope : ReadBack.Walk) (writes : SimpTheorems) (named? condition? : Option Name)
    (target? : Option Nat := none) (advanced := false) : TacticM Bool := withMainContext do
  let old ← currentState (← getMainGoal)
  let some (written, pc, location) ← currentPc old | throwError (← noAddress "rivet_step" old)
  reporting m!"rivet_step, at the instruction at 0x{Fetch.hex pc}" do
  -- An address given by a definition is passed as its value, so the next address is a literal too.
  let (address, location) ← if (← getBitVecValue? written).isSome then pure (written, location) else do
    let address := toExpr (BitVec.ofNat 64 pc)
    let status := mkApp (mkConst ``MachineState.status) old
    pure (address, ← mkExpectedTypeHint location (← mkEq status (mkApp (mkConst ``ExecutionStatus.running) address)))
  let mainGoal ← getMainGoal
  let (operation, instructionProof) ← try fetch scope old address pc catch error =>
    let some target := target? | throw error
    throwError "{error.toMessageData}\nThe requested endpoint was 0x{Fetch.hex target}."
  let (name, operands) ← contractFor scope old pc operation
  -- A step that splits the proof in two says so.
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
  -- 1. The contract, with side conditions as goals; discharge what we can.
  let mut unsolved : Array MVarId := #[]
  -- Goals left open by earlier steps (unproved side conditions) stay open, after ours.
  let pending := (← getGoals).filter (· != mainGoal)
  let outer := (← whnfR (← instantiateMVars (← mainGoal.getType))).getAppArgs.extract 0 3
  let (proof, goals) ← instantiate (← sequenceRule name) (outer ++ #[address] ++ operands ++ #[old])
  let mut continuations := #[]
  for side in goals do
    match ← side.getTag with
    | `rivet_continue =>
      side.setTag (← mainGoal.getTag)
      let (_, branch) ← side.introNP (getIntrosSize (← instantiateMVars (← side.getType)))
      continuations := continuations.push branch
    | `location => side.assign location
    | `fetched =>
      -- Matching the instruction evidence also fixes the length in the postcondition.
      unless ← isDefEq (← side.getType) (← inferType instructionProof) do
        throwError "rivet_step: unexpected instruction at {pc}"
      side.assign instructionProof
    | _ =>
      if let some remaining ← discharge scope pc side then unsolved := unsolved.push remaining
  -- A branch follows its condition when it reads back to `True` or `False`, and otherwise splits.
  let mut decidedBranch? : Option (Bool × Expr) := none
  let mut test? : Option Expr := none
  if let some (_, what, yes, no) := branch? then
    let block ← continuations[0]!.withContext do whnfR (← instantiateMVars (← continuations[0]!.getType))
    let_expr ite _ test _ _ _ := block.getArg! 3 | throwError "rivet_step: `{name}` does not end in `if`"
    if condition?.isNone then
      let walked ← scope.walk test
      if walked.expr.isConstOf ``True then
        decidedBranch? := some (true, ← mkEqMPR (← walked.getProof' test) (mkConst ``True.intro))
      else if walked.expr.isConstOf ``False then
        decidedBranch? := some (false, Lean.mkLambda `h .default test (← mkEqMP (← walked.getProof' test) (.bvar 0)))
      else
        throwError "rivet_step: the instruction at 0x{Fetch.hex pc} is {what}, and its condition is not \
          decided:{indentExpr walked.expr}\n{splitHint yes no}"
    else test? := some test
  -- 2. Continue from the successor, its preserved code, and the instruction postcondition.
  mainGoal.assign proof
  if let some test := test? then
    let (yes, no) ← continuations[0]!.byCases test `rivet_fact_path
    continuations := #[yes.mvarId, no.mvarId]
  let fields := getStructureFields (← getEnv) ``MachineState
  let internal := fields.map fun field => Name.mkSimple s!"rivet_fact_{field}"
  let stepped ← continuations.mapIdxM fun i goal => goal.withContext <|
    withLocalDeclD `rivet_next (mkConst ``MachineState) fun state => do
    let block ← whnfR (← instantiateMVars (← goal.getType))
    -- Select the successor before projecting fields. Simplifying a test such as
    -- `true ∧ count = 0` first can hide the path proof and retain every prior write.
    let result := block.getArg! 3
    let (update, selected?) ← if branch?.isSome then do
      let (taken, path) ← match decidedBranch? with
        | some choice => pure choice
        | none => pure (i == 0, ← getFVarFromUserName `rivet_fact_path)
      let_expr ite ty test inst yes no := result | unreachable!
      let law := if taken then ``ite_eq_left else ``ite_eq_right
      let eq := mkApp6 (mkConst law [Level.one]) test inst path ty yes no
      pure (if taken then yes else no, some eq)
    else pure (result, none)
    -- Share reductions across the projections. Spell register aliases before expanding a
    -- write, whose decidability instance retains the original register expression.
    let ctx := scope.context.setSimpTheorems (scope.context.simpTheorems.push writes)
    let mut updates : Simp.State := {}
    let mut projections : Array Hypothesis := #[]
    for ((field, name), i) in (fields.zip internal).zipIdx do
      let proj := mkConst (`Rivet.MachineState ++ field)
      let rhs := (← projectCore? update i).getD (mkApp proj update)
      -- An inherited field already has its normal form in the walk.
      let (expanded, next) ← if rhs == mkApp proj old then
          pure (({ expr := rhs } : Simp.Result), updates)
        else simpCore rhs ctx scope.reductions (s := updates)
      updates := ReadBack.caches next
      let lhs := mkApp proj state
      let result ← expanded.mkEqTrans (← checkpoint scope old lhs expanded.expr)
      projections := projections.push {
        userName := name, type := ← mkEq lhs result.expr
        value := ← result.getProof }
    let code ← getFVarFromUserName `rivet_fact_code
    let some (_, _, rhs) := (← inferType code).eq? | unreachable!
    let kept ← match selected? with
      | none => pure code
      | some eq => mkEqTrans (← mkEqSymm (← mkCongrArg (mkConst ``MachineState.code) eq)) code
    let lhs := mkApp (mkConst ``MachineState.code) state
    let result ← checkpoint scope old lhs rhs
    projections := projections.push {
      userName := `rivet_fact_code
      type := ← mkEq lhs result.expr
      value := ← mkEqTrans kept (← result.getProof' rhs) }
    let mut replaced := #[state.fvarId!, code.fvarId!]
    if let some path := (← getLCtx).findFromUserName? `rivet_fact_path then
      let result ← scope.walk path.type
      let proof ← mkEqMP (← result.getProof' path.type) path.toExpr
      projections := projections.push { userName := path.userName, type := result.expr, value := proof }
      replaced := replaced.push path.fvarId
    -- Apply the continuation to the update and its normalized projections.
    let target := mkApp block.appFn! state
    let premises := projections.foldr (init := target) fun h body => mkForall h.userName .default h.type body
    let signature ← mkForallFVars #[state] premises
    let rule ← mkFreshExprSyntheticOpaqueMVar signature (← goal.getTag)
    let applied := mkAppN (mkApp (.bvar 0) update) (projections.map (·.value))
    let applied := Expr.letE `next signature rule applied false
    goal.assign (← match selected? with
      | none => pure applied
      | some eq => mkEqMPR (← mkCongrArg block.appFn! eq) applied)
    let (_, goal) ← rule.mvarId!.introNP (projections.size + 1)
    dropStates goal scope.history replaced
  -- Normalize before naming the memory and state.
  let mut finished := #[]
  let mut reached := false
  for (branch, index) in stepped.zipIdx do
    let goal ← nameMemory branch pc operation
    let state ← currentState goal
    goal.setFVarType state.fvarId! (mkAnnotation `Rivet.Step.state (mkConst ``MachineState))
    if let some target := target? then
      let some (_, pc, _) ← goal.withContext (currentPc state)
        | throwError (← goal.withContext (noAddress "rivet_step to" state))
      reached := pc == target
    let named? := if target?.isNone || reached then named? else none
    let finalName ← named?.elim (mkFreshUserName `s) pure
    let lctx ← goal.withContext getLCtx
    let mut renamed := lctx.setUserName state.fvarId! finalName
    for fact in internal.push `rivet_fact_code do
      if let some decl := lctx.findFromUserName? fact then
        let field := (fact.toString.drop "rivet_fact_".length).toString
        renamed := renamed.setUserName decl.fvarId (← match named? with
          | some state => pure (state.appendAfter s!"_{field}")
          | none => mkFreshUserName `h)
    if let (some condition, some decl) := (condition?, lctx.findFromUserName? `rivet_fact_path) then
      renamed := renamed.setUserName decl.fvarId condition
    if let (some (_, _, yes, no), some _) := (branch?, test?) then goal.setTag (if index == 0 then yes else no)
    if let some (_, tag) := call? then goal.setTag (if index == 0 then tag else `failed)
    goal.modifyLCtx fun _ => renamed.foldl (init := { auxDeclToFullName := renamed.auxDeclToFullName }) LocalContext.addDecl
    finished := finished.push goal
  setGoals (finished.toList ++ unsolved.toList ++ pending)
  return reached

@[tactic rivetStep] meta def Step.evalRivetStep : Tactic := fun stx => do
  let name? (arg : Syntax) := if arg.getNumArgs > 0 then some arg[1].getId else none
  discard <| run (← ReadBack.Walk.make (← getMainGoal)) (← writeTheorems) (name? stx[1]) (name? stx[2])

syntax (name := rivetStepTo) "rivet_step" &" to " term (" as " ident)? : tactic

-- Steps until the block is at the address, the last step naming its state when asked. Conditional
-- jumps whose condition simplifies to `True` or `False` are followed automatically; an undecided
-- branch or fallible system call stops it, as a bare step does.
open Step in
@[tactic rivetStepTo] meta def Step.evalRivetStepTo : Tactic := fun stx => withMainContext <| reporting m!"rivet_step to {stx[2]}" do
  let some target ← Fetch.addressValue? (← withoutRecover <| Term.elabTermAndSynthesize stx[2] (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    | throwError "rivet_step to: expected a concrete address, could not evaluate `{stx[2]}`"
  let named? := if stx[3].getNumArgs > 0 then some stx[3][1].getId else none
  let goal ← getMainGoal
  let state ← currentState goal
  let some (_, pc, _) ← currentPc state | throwError (← noAddress "rivet_step to" state)
  if pc == target then
    if named?.isSome then throwError "rivet_step to: the block is already at 0x{Fetch.hex target}, so no step is named"
    return
  let mut pending := (← getGoals).erase goal
  let writes ← writeTheorems
  let mut scope ← ReadBack.Walk.make goal
  -- Bound the depth of the nested continuation proof. Each chunk abstracts
  -- only its own open goals, leaving earlier side conditions in place.
  let mut start := goal
  let mut length := 0
  repeat
    let reached ← run scope writes named? none (some target) ((← getMainGoal) != goal)
    length := length + 1
    if reached || length == 64 then
      let opened := (← getGoals).filter (!pending.contains ·)
      closeStep start opened.toArray
      if reached then return
      start ← getMainGoal
      pending := pending ++ opened.erase start
      length := 0
    scope ← ReadBack.Walk.make (← getMainGoal) (prior? := some scope)

end Rivet.Internal
end
