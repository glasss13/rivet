module
public import Rivet.Laws.Changes
public import Rivet.Laws.SimpSet
public import Rivet.Loader.Starts
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Simp.Main
public meta import Lean.Meta.Tactic.Cleanup
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

namespace Step

-- Record the instruction responsible for a store so diagnostics can name it.
inductive StoredBy (memory : Memory) (address : Nat) (operation : Op) : Prop
  | intro

end Step

namespace ReadBack

meta def mentions (e : Expr) (p : FVarId → Bool) : Bool :=
  (e.findExt? fun sub =>
    if !sub.hasFVar then .done
    else if sub.isFVar && p sub.fvarId! then .found
    else .visit).isSome

meta def clearFacts (goal : MVarId) (drop : Array FVarId) : MetaM MVarId := goal.withContext do
  if drop.isEmpty then return goal
  let ctx ← getLCtx
  if (← instantiateMVars (← goal.getType)).hasMVar || (← ctx.anyM fun d => do
      if (← instantiateMVars d.type).hasMVar then return true
      if let some v := d.value? true then return (← instantiateMVars v).hasMVar
      return false) then
    return (← goal.tryClearMany' drop).1
  return ← goal.cleanup (ctx.getFVarIds.filter (!drop.contains ·)) false

meta partial def listItems (list : Expr) : MetaM (Array Expr) := do
  let list ← whnfD list
  if list.isAppOfArity ``List.nil 1 then return #[]
  if list.isAppOfArity ``List.cons 3 then return #[list.getArg! 1] ++ (← listItems (list.getArg! 2))
  throwError "automatic framing could not enumerate this change list:{indentExpr list}"

meta def registerFile? (read : Expr) : Option (Name × Name) :=
  if read.isAppOfArity ``MachineState.registers 2 then
    some (``Changes.registers, ``MachineState.SameExcept.sameRegisters)
  else if read.isAppOfArity ``MachineState.xmmRegisters 2 then some (``Changes.xmm, ``MachineState.SameExcept.sameXmm)
  else none

meta def changedRegisters (c : Expr) (listed : Name := ``Changes.registers) : MetaM (Array Name) := do
  (← listItems (mkApp (mkConst listed) c)).mapM fun register => do
    let some name := (← whnfD register).constName?
      | throwError "automatic framing needs a concrete register here:{indentExpr register}"
    return name

-- Only restricted frames preserve registers and memory. Every frame preserves code.
meta structure History where
  instructions : Std.HashMap Expr (Expr × Expr) := {}
  equations : Std.HashMap Expr (Expr × Expr) := {}
  stores : Std.HashMap FVarId (Expr × Expr) := {}
  nested : Std.HashMap Expr (Array (Expr × Expr × Expr)) := {}
  sameCode : Std.HashMap Expr (Expr × Expr) := {}
  later : Std.HashSet FVarId := {}
  users : Array LocalDecl := #[]
  lets : Array FVarId := #[]

meta def isStepState (state : Expr) : MetaM Bool := do
  let .fvar id := state | return false
  return (annotation? `Rivet.Step.state (← id.getType)).isSome

meta def History.read : MetaM History := do
  let mut h : History := {}
  for decl in ← getLCtx do
    if (annotation? `Rivet.Step.state decl.type).isSome then
      h := { h with later := h.later.insert decl.fvarId }
      continue
    if decl.isImplementationDetail then
      if let some (memory, pc, op) := decl.type.app3? ``Step.StoredBy then
        h := { h with instructions := h.instructions.insert memory (pc, op) }
      continue
    let type ← instantiateMVars decl.type
    if let some (t, earlier, c) := type.app3? ``MachineState.SameExcept then
      if t == earlier then continue
      if t.isFVar then h := { h with later := h.later.insert t.fvarId! }
      let sameCode := mkApp4 (mkConst ``MachineState.SameExcept.sameCode) t earlier c decl.toExpr
      h := { h with sameCode := h.sameCode.insert t (earlier, sameCode) }
      unless (← whnfD (mkApp (mkConst ``Changes.unrestricted) c)).isConstOf ``Bool.false do continue
      h := { h with nested := h.nested.insert t (#[(earlier, c, decl.toExpr)] ++ h.nested[t]?.getD #[]) }
      continue
    if let some (_, lhs, rhs) := type.eq? then
      if let .app (.const field _) state := lhs then
        if field.getPrefix == ``MachineState && (← isStepState state) then
          h := { h with equations := h.equations.insertIfNew lhs (rhs, decl.toExpr) }
          continue
      if let .fvar id := lhs then
        if rhs.isAppOfArity ``Memory.storeBytes 4 then
          h := { h with stores := h.stores.insertIfNew lhs.fvarId! (rhs, decl.toExpr), later := h.later.insert id }
          continue
    if decl.isLet then h := { h with lets := h.lets.push decl.fvarId }
    if ← isProp type then h := { h with users := h.users.push decl }
  return h

meta def History.keptBy (h : History) (state : Expr) := h.nested[state]?.getD #[]

-- Private projections and constructors have mangled names. Respect the same boundary as field notation.
meta def nameable (record part : Name) : Bool :=
  part == .str record part.getString!

meta def splits (type : Expr) : CoreM Bool := do
  let some name := type.getAppFn.constName? | return false
  let env ← getEnv
  return isStructure env name && nameable name (getStructureCtor env name).name

meta partial def parts (proof type : Expr) (whole : Array Name := #[]) (also : Array Name := #[]) : MetaM (Array (Expr × Expr)) := do
  let type ← whnfR (← instantiateMVars type)
  unless ← isProp type do return #[]
  let some name := type.getAppFn.constName? | return #[(proof, type)]
  let env ← getEnv
  unless isStructure env name && !whole.contains name do return #[(proof, type)]
  let fields := (getStructureFields env name).filter fun field =>
    (getProjFnForField? env name field).any (nameable name)
  if fields.isEmpty then return #[(proof, type)]
  let found ← fields.flatMapM fun field => do
    let part ← mkProjection proof field
    parts part (← inferType part) whole also
  return if also.contains name then #[(proof, type)] ++ found else found

-- Unfold state-dependent abbreviations so the walk can reach the reads inside them.
meta def openAbbrev (later : Std.HashSet FVarId) : Simp.DSimproc := fun e => do
  unless e.hasFVar do return .continue
  let some name := e.getAppFn.constName? | return .continue
  if (← isProjectionFn name) || !(← isReducible name) then return .continue
  let toState ← e.getAppArgs.anyM fun argument => do
    if mentions argument later.contains then return true
    return argument.isFVar && (← inferType argument).isConstOf ``MachineState
  unless toState do return .continue
  let some unfolded ← unfoldDefinition? e | return .continue
  return .visit unfolded.headBeta

meta def History.leaves (history : History) (read : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (listed, _) := registerFile? read | return none
  let some name := read.appArg!.constName? | return none
  (history.keptBy read.appFn!.appArg!).findM? fun (_, c, _) => do
    let some changed ← try some <$> changedRegisters c listed catch _ => pure none | return false
    return !changed.contains name

meta def unchangedRegister (history : History) : Simp.Simproc := fun e => do
  let some (listed, law) := registerFile? e | return .continue
  let some (earlier, c, kept) ← history.leaves e | return .continue
  let state := e.appFn!.appArg!
  let register := e.appArg!
  let out ← mkDecideProof (mkNot (← mkAppM ``Membership.mem #[mkApp (mkConst listed) c, register]))
  return .visit { expr := mkApp2 e.appFn!.appFn! earlier register,
                  proof? := mkApp7 (mkConst law) state earlier c kept (← mkEqRefl (mkConst ``Bool.false)) register out }

meta def unchangedField (field flag law : Name) (untouched : Expr) (history : History) : Simp.Simproc := fun e => do
  let some state := e.app1? field | return .continue
  for (earlier, c, kept) in history.keptBy state do
    if (← whnfD (mkApp (mkConst flag) c)) == untouched then
      return .visit { expr := mkApp e.appFn! earlier,
                      proof? := mkApp6 (mkConst law) state earlier c kept (← mkEqRefl (mkConst ``Bool.false))
                        (← mkEqRefl untouched) }
  return .continue

meta def noRemapping : Expr := mkApp (mkConst ``Option.none [0]) (mkApp (mkConst ``List [0]) (mkConst ``Region))

meta def unchangedKernel : History → Simp.Simproc :=
  unchangedField ``MachineState.kernel ``Changes.kernel ``MachineState.SameExcept.sameKernel noRemapping

meta def unchangedFiles : History → Simp.Simproc :=
  unchangedField ``MachineState.files ``Changes.files ``MachineState.SameExcept.sameFiles (mkConst ``Bool.false)

meta def unchangedCode (history : History) : Simp.Simproc := fun e => do
  let some state := e.app1? ``MachineState.code | return .continue
  let some (earlier, kept) := history.sameCode[state]? | return .continue
  return .visit { expr := mkApp e.appFn! earlier, proof? := kept }

end ReadBack

end Rivet.Internal
