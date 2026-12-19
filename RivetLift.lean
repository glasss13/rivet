import Rivet
import Lean

open Lean Meta Elab Tactic Rivet Rivet.Internal

private def usage :=
  "Usage: lake exe rivet-lift IMAGE START STOP REGISTER NAME [START STOP REGISTER NAME ...]\n\n" ++
  "Build the image module with `lake build IMAGE` first.\n" ++
  "Select straight-line register instructions in [START, STOP) and one 64-bit output like rax.\n" ++
  "Print one checked Lean module with NAME and NAME_spec for each range to stdout.\n" ++
  "Edit the generated contracts to keep other outputs.\n\n" ++
  "  lake exe rivet-lift Lz4RoundTripImage 0x401560 0x40156b rbp matched > Proof/Matched.lean"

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

private def renderLift (code : Ident) (output fn : Name) (start stop : NumLit)
    (registers : Array Name) : TacticM (String × String) := withMainContext do
  let goal ← getMainGoal
  let block ← blockGoal "rivet-lift" goal
  let s := block.getArg! 0
  let t := block.getArg! 3
  let read (state : Expr) (reg : Name) :=
    mkApp2 (mkConst ``MachineState.registers) state (mkConst reg)
  let walk ← ReadBack.Walk.make goal
  let value := (← walk.walk (read t (``Reg ++ output))).expr
  let changed ← registers.filterM fun reg => do
    return (← walk.walk (read t reg)).expr != read s reg
  let reads ← IO.mkRef (#[] : Array Expr)
  value.forEach' fun e => do
    if let some (state, reg) := e.app2? ``MachineState.registers then
      if state == s && reg.isConst then
        reads.modify (·.push e)
        return false
    if e.isApp && e.appArg! == s && (ReadBack.location? e).isSome then
      throwError "{output} depends on the incoming {e.getAppFn.constName!.getString!}. \
        Include the instruction setting it, or use `rivet_step`."
    if e.isFVar then
      throwError "the result needs more than input registers.{indentExpr value}"
    return e.hasFVar
  let inputs ← reads.get
  let args := inputs.mapIdx fun i _ =>
    (if inputs.size == 1 then `x else (`x).appendIndexAfter (i + 1), mkApp (mkConst ``BitVec) (mkNatLit 64))
  let body ← withLocalDeclsDND args fun xs => do
    let body := value.replace fun e => (inputs.idxOf? e).map (xs[·]!)
    let shared ← share body
    withOptions (fun _ => pp.deepTerms.set {} true) do
      return (← PrettyPrinter.ppExpr shared).pretty 96
  let binders := if inputs.isEmpty then "" else
    " (" ++ " ".intercalate (args.toList.map (·.1.toString)) ++ " : BitVec 64)"
  let before := if inputs.isEmpty then "_" else if fn == `s then "initial" else "s"
  let after := if fn == `t then "final" else "t"
  let tokens := Parser.getTokenTable (← getEnv)
  let render (n : Name) := n.toStringWithToken (isToken := fun s => (tokens.find? s).isSome)
  let name := render fn
  let call := inputs.foldl (init := name) fun text e =>
    text ++ s!" ({before}.registers .{e.appArg!.constName!.getString!})"
  let changes := ", ".intercalate (changed.toList.map fun reg => "." ++ reg.getString!)
  let start := start.raw[0].getAtomVal
  let stop := stop.raw[0].getAtomVal
  let decl := s!"def {name}{binders} : BitVec 64 :=\n  {body.replace "\n" "\n  "}"
  let proof := s!"theorem {render (fn.appendAfter "_spec")} : Rivet.Block ({render code.getId}.at {start}) \{\n" ++
    s!"    changes _ _ := \{ registers := [{changes}] }\n" ++
    s!"    ensures {before} {after} := {after}.status = .running {stop} ∧\n" ++
    s!"      {after}.registers .{output} = {call} } := by\n" ++
    s!"  intro {before} _ _\n  rivet_step to {stop}\n  unfold {name}\n  exact Rivet.Block.done"
  return (decl, proof)

private def elabLift (code : Ident) (start stop : NumLit) (output fn : Name) :
    Command.CommandElabM (String × String) := do
  let (decl, proof) ← Command.liftTermElabM do
    let regs := (← getConstInfoInduct ``Reg).ctors.toArray
    unless regs.contains (``Reg ++ output) do
      throwError "expected a 64-bit register name such as `rax`, got `{output}`"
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
      renderLift code output fn start stop regs
    (extract { elaborator := `RivetLift, recover := false }).run' { goals := [probe.mvarId!] }
  Command.withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
    for src in [decl, proof] do
      let cmd ← ofExcept <| Parser.runParserCategory (← getEnv) `command src
      Command.elabCommand cmd
      if let some err := (← get).messages.toList.find? (·.severity == .error) then
        throwError "generated source did not check.\n{err.data}"
  return (decl, proof)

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
  while let start :: stop :: reg :: name :: rest := pending do
    let (decl, proof) ← try
      elabLift (mkIdent code.name) (← address start)
        (← address stop) reg.toName (← leanName name)
    catch e =>
      throwError "could not lift {name} [{start}, {stop}){indentD e.toMessageData}"
    source := source ++ "\n\n" ++ decl ++ "\n\n" ++ proof
    pending := rest
  return source

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  let image :: ranges := args | IO.eprintln usage; return 1
  if ranges.isEmpty || ranges.length % 4 != 0 then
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
