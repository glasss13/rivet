import Rivet
import Lean

open Lean Meta Elab Tactic Rivet Rivet.Internal

private def usage :=
  "Usage: lake exe rivet-lift IMAGE START STOP NAME [START STOP NAME ...]\n\n" ++
  "Build the image module with `lake build IMAGE` first.\n" ++
  "Select straight-line register instructions in [START, STOP).\n" ++
  "Print checked Lean to stdout with NAME.reg for each changed register and NAME_spec.\n" ++
  "The contract includes all flags determined by the inputs.\n\n" ++
  "  lake exe rivet-lift Lz4RoundTripImage 0x401560 0x40156b matched > Proof/Matched.lean"

private def leanName (s : String) : IO Name := do
  unless (s.splitOn ".").all (fun p => !p.isEmpty && isIdFirst p.front && (p.drop 1).all isIdRest) do
    throw <| IO.userError s!"expected a Lean name, got '{s}'"
  return s.toName

private def checkRange (code : Expr) (start stop : Nat) : MetaM Unit := do
  unless start < stop && stop < 2^64 do
    throwError "expected a nonempty range of increasing 64-bit addresses"
  let supported := [``Op.nop, ``Op.binary, ``Op.lea, ``Op.movzx, ``Op.movsx, ``Op.mov, ``Op.shift, ``Op.rotate,
    ``Op.imul, ``Op.mul, ``Op.tzcnt, ``Op.bt, ``Op.not, ``Op.neg, ``Op.inc, ``Op.dec, ``Op.setcc, ``Op.cmovcc]
  let mut pc := start
  while pc < stop do
    checkSystem "rivet-lift"
    let (op, length, _) ← match ← Fetch.prove code pc with
      | .ok result => pure result
      | .error message => throwError message
    unless supported.any op.isAppOf && !op.getAppArgs.any (·.isAppOf ``Operand.memory) do
      throwError "the instruction at 0x{Fetch.hex pc} is outside the straight-line register subset. \
        End the lift before it and use `rivet_step` there.{indentExpr op}"
    let some bytes ← getNatValue? length | unreachable!
    let next := pc + bytes
    if next > stop then
      throwError "0x{Fetch.hex stop} is inside the instruction at 0x{Fetch.hex pc}. \
        The next instruction starts at 0x{Fetch.hex next}."
    pc := next

private def share (body : Expr) : MetaM Expr := do
  let mut seen : Std.HashSet Expr := {}
  let mut shared : Array Expr := #[]
  let mut pending := #[body]
  while let some e := pending.back? do
    pending := pending.pop
    unless e.hasFVar && e.isApp && !e.hasLooseBVars do continue
    if seen.contains e then
      if !shared.contains e && (← inferType e).isAppOf ``BitVec then
        shared := shared.push e
    else
      seen := seen.insert e
      -- In `a + b` and `a + c`, visiting the shared partial application `(a + ·)` once misses a use of `a`.
      pending := pending ++ e.getAppArgs
  let terms := shared.qsort (·.approxDepth < ·.approxDepth)
  let mut result := body
  for (term, i) in terms.zipIdx.reverse do
    let x := mkFVar (← mkFreshFVarId)
    let rest := result.replace fun e => if e == term then some x else none
    result := mkLet ((`v).appendIndexAfter (i + 1)) (← inferType term) term (rest.abstract #[x])
  return result

private def flags := #[``MachineState.zeroFlag, ``MachineState.carryFlag,
  ``MachineState.signFlag, ``MachineState.overflowFlag]

private def pretty (expr : Expr) : MetaM String := do
  withOptions (fun _ => pp.deepTerms.set {} true) do
    return (← PrettyPrinter.ppExpr (← share expr)).pretty 96

private def renderLift (code : Ident) (fn : Name) (start stop : NumLit) :
    TacticM (Array String) := withMainContext do
  let goal ← getMainGoal
  let block ← blockGoal "rivet-lift" goal
  let s := block.getArg! 0
  let t := block.getArg! 3
  let walk ← ReadBack.Walk.make goal
  let result (location : Expr) : MetaM Expr := do
    let value := (← walk.walk location).expr
    Meta.transform value (post := fun e => do
      -- The original Decidable instance can still refer to an intermediate state.
      let_expr ite _ cond _ yes no := e | return .done e
      return .done (← mkAppM ``ite #[cond, yes, no]))
  let tokens := Parser.getTokenTable (← getEnv)
  let render (n : Name) := n.toStringWithToken (isToken := fun s => (tokens.find? s).isSome)
  let before := if (`s).isPrefixOf fn then "initial" else "s"
  let after := if (`t).isPrefixOf fn then "final" else "t"
  let read (state : Expr) (reg : Name) :=
    mkApp2 (mkConst ``MachineState.registers) state (mkConst reg)
  let mut decls := #[]
  let mut names := #[]
  let mut changes := #[]
  let mut equations := #[]
  let mut outputs : Std.HashMap Expr Expr := {}
  let mut usesInput := false
  let mut incoming := #[]
  for reg in (← getConstInfoInduct ``Reg).ctors do
    let value ← result (read t reg)
    if value == read s reg then continue
    if value.hasFVar then
      outputs := outputs.insert value (read t reg)
      if let some (width, _, low) := value.app3? ``BitVec.setWidth then
        if (← getNatValue? width).any (· < 64) then
          outputs := outputs.insert low (← mkAppM ``BitVec.setWidth #[width, read t reg])
    let reads ← IO.mkRef (#[] : Array Expr)
    value.forEach' fun e => do
      if let some (state, r) := e.app2? ``MachineState.registers then
        if state == s && r.isConst then
          reads.modify (·.push e)
          return false
      if e.isApp && e.appArg! == s && flags.any e.isAppOf then
        reads.modify (·.push e)
        return false
      if e.isFVar then
        throwError "{reg.getString!} is not determined by the input registers and flags.{indentExpr value}"
      return e.hasFVar
    let inputs ← reads.get
    let args ← inputs.mapIdxM fun i e => do
      let x := if inputs.size == 1 then `x else (`x).appendIndexAfter (i + 1)
      return (x, ← inferType e)
    let body ← withLocalDeclsDND args fun xs =>
      pretty (value.replace fun e => (inputs.idxOf? e).map (xs[·]!))
    let name := render (fn ++ Name.mkSimple reg.getString!)
    let mut binders := ""
    let mut call := name
    for input in inputs, (x, _) in args do
      if input.isAppOf ``MachineState.registers then
        binders := binders ++ s!" ({x} : BitVec 64)"
        call := call ++ s!" ({before}.registers .{input.appArg!.constName!.getString!})"
      else
        binders := binders ++ s!" ({x} : Bool)"
        let flag := input.getAppFn.constName!.getString!
        call := call ++ s!" {before}.{flag}"
        unless incoming.contains flag do incoming := incoming.push flag
    usesInput := usesInput || !inputs.isEmpty
    decls := decls.push s!"def {name}{binders} : BitVec 64 :=\n  {body.replace "\n" "\n  "}"
    names := names.push name
    changes := changes.push ("." ++ reg.getString!)
    equations := equations.push s!"{after}.registers .{reg.getString!} = {call}"
  for flag in flags do
    let value ← result (mkApp (mkConst flag) t)
    if (value.find? fun e => e.isFVar && e != s).isSome then continue
    let value := value.replace fun e => outputs[e]?
    let rhs ← withLocalDeclD before.toName (mkConst ``MachineState) fun initial =>
      withLocalDeclD after.toName (mkConst ``MachineState) fun final =>
        pretty (value.replaceFVars #[s, t] #[initial, final])
    usesInput := usesInput || value.containsFVar s.fvarId!
    let rhs := if !value.isApp || value.appArg! == s then rhs else s!"({rhs.replace "\n" "\n        "})"
    equations := equations.push s!"{after}.{flag.getString!} = {rhs}"
  let start := start.raw[0].getAtomVal
  let stop := stop.raw[0].getAtomVal
  let before := if usesInput then before else "_"
  let post := " ∧\n      ".intercalate (s!"{after}.status = .running {stop}" :: equations.toList)
  let mut steps := incoming.map fun flag => s!"cases h_{flag} : {before}.{flag}"
  steps := steps.push s!"rivet_step to {stop}"
  unless names.isEmpty do steps := steps.push ("unfold " ++ " ".intercalate names.toList)
  let separator := if incoming.isEmpty then "\n  " else " <;>\n  "
  let script := separator.intercalate (steps.push "exact Rivet.Block.done").toList
  let proof := s!"theorem {render (fn.appendAfter "_spec")} : Rivet.Block ({render code.getId}.at {start}) \{\n" ++
    s!"    changes _ _ := \{ registers := [{", ".intercalate changes.toList}] }\n" ++
    s!"    ensures {before} {after} := {post} } := by\n" ++
    s!"  intro {before} _ _\n  {script}"
  return decls.push proof

private def elabLift (code : Ident) (start stop : NumLit) (fn : Name) :
    Command.CommandElabM (Array String) := do
  let decls ← Command.liftTermElabM do
    checkRange (← Term.elabTermAndSynthesize code (mkConst ``Code)) start.getNat stop.getNat
    let type ← Term.elabType (← `(Block (Code.at $code $start) {
      changes _ _ := {}
      ensures _ _ := True }))
    let probe ← mkFreshExprSyntheticOpaqueMVar type
    let extract : TacticM _ := do
      evalTactic (← `(tactic| intro s entry _))
      evalTactic (← `(tactic| rivet_step to $stop))
      unless (← getUnsolvedGoals).length == 1 do
        throwError "expected one path with no outstanding side conditions"
      renderLift code fn start stop
    (extract { elaborator := `RivetLift, recover := false }).run' { goals := [probe.mvarId!] }
  Command.withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
    for src in decls do
      let cmd ← ofExcept <| Parser.runParserCategory (← getEnv) `command src
      Command.elabCommand cmd
      if let some err := (← get).messages.toList.find? (·.severity == .error) then
        throwError "generated source did not check.\n{err.data}"
  return decls

private def generate (image : Name) (ranges : List String) : Command.CommandElabM String := do
  let env ← getEnv
  let some idx := env.getModuleIdx? image | throwError "could not import {image}"
  let #[code] := env.header.moduleData[idx]!.constants.filter (·.type.isConstOf ``Rivet.Code)
    | throwError "expected {image} to define exactly one public value of type `Rivet.Code`"
  let address (s : String) : Command.CommandElabM NumLit := do
    if let .ok n := Parser.runParserCategory env `term s then
      if n.isNatLit?.isSome then return ⟨n⟩
    throwError "expected an address, got '{s}'"
  let mut source := "@[expose] public section"
  Command.elabCommand (← ofExcept <| Parser.runParserCategory env `command source)
  let mut pending := ranges
  while let start :: stop :: name :: rest := pending do
    let decls ← try
      elabLift (mkIdent code.name) (← address start)
        (← address stop) (← leanName name)
    catch e =>
      throwError "could not lift {name} [{start}, {stop}){indentD e.toMessageData}"
    source := source ++ "\n\n" ++ "\n\n".intercalate decls.toList
    pending := rest
  return source

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  let image :: ranges := args | IO.eprintln usage; return 1
  if ranges.isEmpty || ranges.length % 3 != 0 then
    IO.eprintln usage
    return 1
  try
    let image ← leanName image
    let header := s!"module\npublic import {image}\n"
    initSearchPath (← findSysroot)
    let (imports, _, _) ← parseImports header
    let source ← IO.withStdout (← IO.getStderr) do
      unsafe enableInitializersExecution
      let env ← try
        importModules imports {} (loadExts := true) (level := .exported) (leakEnv := true)
      catch e =>
        throw <| IO.userError s!"could not load {image}. Run `lake build {image}` first.\n{e}"
      (liftCommandElabM (generate image ranges)).toIO'
        { fileName := "rivet-lift", fileMap := default } { env, infoState.enabled := false }
    IO.println (header ++ source)
    return 0
  catch e =>
    IO.eprintln s!"rivet-lift: {e}"
    return 1
