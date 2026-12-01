module
public import Rivet.Laws.Changes
public import Rivet.Laws.SimpSet
public import Rivet.Loader.Starts
public meta import Lean
-- What the read-back finds in scope: the steps' facts, the stores', the nested blocks' `Except`, and
-- the states and hypotheses they make; and the read-back of registers, the kernel and the code.
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

namespace Step

-- Marks a store's memory `mₙ`, with the instruction that made it, for errors that name the store.
inductive StoredBy (memory : Memory) (address : Nat) (operation : Op) : Prop
  | intro

end Step

namespace ReadBack

meta partial def listItems (list : Expr) : MetaM (Array Expr) := do
  let list ← whnfD list
  if list.isAppOfArity ``List.nil 1 then return #[]
  if list.isAppOfArity ``List.cons 3 then return #[list.getArg! 1] ++ (← listItems (list.getArg! 2))
  throwError "a change lists its registers and regions one by one; this is not such a list:{indentExpr list}"

-- A read of a register or a vector register: where a change lists such registers, and the law that a
-- block keeps the ones its change does not list.
meta def registerFile? (read : Expr) : Option (Name × Name) :=
  if read.isAppOfArity ``MachineState.registers 2 then
    some (``Changes.registers, ``MachineState.Except.sameRegisters)
  else if read.isAppOfArity ``MachineState.xmmRegisters 2 then some (``Changes.xmm, ``MachineState.Except.sameXmm)
  else none

meta def changedRegisters (c : Expr) (listed : Name := ``Changes.registers) : MetaM (Array Name) := do
  (← listItems (mkApp (mkConst listed) c)).mapM fun register => do
    let some name := (← whnfD register).constName?
      | throwError "a change names its registers; this is not a register name:{indentExpr register}"
    return name

-- What the block did, read from the context once: what each step says of the state it ends in, and what
-- a call's postcondition says of the state it ends in (one register, `t.registers .rsp = …`, only a call
-- says); each store's memory and what it is; each nested block's `t.Except earlier c`, newest first; and
-- for each state an earlier one whose code it holds, `t.Holds earlier.code`, by a step, a nested block or a
-- hypothesis.
meta structure History where
  instructions : Std.HashMap Expr (Expr × Expr) := {}
  equations : Std.HashMap Expr (Expr × Expr) := {}
  stores : Std.HashMap FVarId (Expr × Expr) := {}
  nested : Std.HashMap Expr (Array (Expr × Expr × Expr)) := {}
  code : Std.HashMap Expr (Array (Expr × Expr)) := {}
  stepCode : Std.HashMap FVarId FVarId := {}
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
    if let some (t, earlier, c) := type.app3? ``MachineState.Except then
      if t == earlier then continue
      if t.isFVar then h := { h with later := h.later.insert t.fvarId! }
      let edge := (earlier, mkApp4 (mkConst ``MachineState.Except.sameCode) t earlier c decl.toExpr)
      h := { h with code := h.code.insert t ((h.code[t]?.getD #[]).push edge) }
      unless (← whnfD (mkApp (mkConst ``Changes.unrestricted) c)).isConstOf ``Bool.false do continue
      h := { h with nested := h.nested.insert t (#[(earlier, c, decl.toExpr)] ++ h.nested[t]?.getD #[]) }
      continue
    if let some (t, code) := type.app2? ``MachineState.Holds then
      if let some earlier := code.app1? ``MachineState.code then
        if t != earlier then
          h := { h with code := h.code.insert t ((h.code[t]?.getD #[]).push (earlier, decl.toExpr)) }
          if ← isStepState t then
            h := { h with stepCode := h.stepCode.insert decl.fvarId t.fvarId! }
            continue
        else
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

-- A record is opened only as you could open it: by the fields you can name, `h.field`, and as a goal by a
-- constructor you can name. A field or constructor made private has a private name, not the record's
-- name and its own.
meta def nameable (record part : Name) : Bool :=
  part == .str record part.getString!

meta def splits (type : Expr) : CoreM Bool := do
  let some name := type.getAppFn.constName? | return false
  let env ← getEnv
  return isStructure env name && nameable name (getStructureCtor env name).name

-- What a fact says, part by part: an `abbrev`'s body, and a record's fields; the records named in `whole` kept whole.
meta partial def parts (proof type : Expr) (whole : Array Name := #[]) : MetaM (Array (Expr × Expr)) := do
  let type ← whnfR (← instantiateMVars type)
  unless ← isProp type do return #[]
  let some name := type.getAppFn.constName? | return #[(proof, type)]
  let env ← getEnv
  unless isStructure env name && !whole.contains name do return #[(proof, type)]
  let fields := (getStructureFields env name).filter fun field =>
    (getProjFnForField? env name field).any (nameable name)
  if fields.isEmpty then return #[(proof, type)]
  fields.flatMapM fun field => do
    let part ← mkProjection proof field
    parts part (← inferType part) whole

-- What `state` holds: the code of each state on the way back from it, and the code a hypothesis says one of
-- them holds: `earlier.Holds code`, a record's field that says so, or a program's `Starts`.
meta def History.loadedByHolder (h : History) : MetaM (Std.HashMap Expr (Array (Expr × Expr))) := do
  let mut byHolder : Std.HashMap Expr (Array (Expr × Expr)) := {}
  for decl in h.users do
    for (proof, part) in ← parts decl.toExpr decl.type #[``Starts] do
      if let some (holder, code) := part.app2? ``MachineState.Holds then
        byHolder := byHolder.insert holder ((byHolder[holder]?.getD #[]).push (code, proof))
      else if let .app (.app (.app (.app (.const ``Starts _) file) layout) _) holder := part then
        let proof ← mkAppM ``Starts.holds #[proof]
        byHolder := byHolder.insert holder ((byHolder[holder]?.getD #[]).push (mkApp2 (mkConst ``Exe.code) file layout, proof))
  return byHolder

meta def History.holds (h : History) (state : Expr) : MetaM (Array (Expr × Expr)) := do
  let byHolder ← h.loadedByHolder
  let mut found := #[(mkApp (mkConst ``MachineState.code) state, mkApp (mkConst ``MachineState.Holds.refl) state)]
  let mut seen : Std.HashSet Expr := ({} : Std.HashSet Expr).insert state
  let mut queue : Array (Expr × Option Expr) := #[(state, none)]
  let mut idx := 0
  while idx < queue.size do
    let (current, kept?) := queue[idx]!
    idx := idx + 1
    for (code, proof) in byHolder[current]?.getD #[] do
      found := found.push (code, match kept? with
        | some kept => mkApp5 (mkConst ``MachineState.Holds.trans) state current code kept proof
        | none => proof)
    for (earlier, hop) in h.code[current]?.getD #[] do
      if seen.contains earlier then continue
      seen := seen.insert earlier
      let code := mkApp (mkConst ``MachineState.code) earlier
      let kept := match kept? with
        | some kept => mkApp5 (mkConst ``MachineState.Holds.trans) state current code kept hop
        | none => hop
      found := found.push (code, kept)
      queue := queue.push (earlier, some kept)
  return found

-- An `abbrev` applied to a state or to what a later state holds, unfolded where it is read back, so that
-- what it reads is read back too and your facts reach inside it.
meta def openAbbrev (later : Std.HashSet FVarId) : Simp.DSimproc := fun e => do
  let some name := e.getAppFn.constName? | return .continue
  if (← isProjectionFn name) || !(← isReducible name) then return .continue
  let toState ← e.getAppArgs.anyM fun argument => do
    if argument.hasAnyFVar later.contains then return true
    return argument.isFVar && (← inferType argument).isConstOf ``MachineState
  unless toState do return .continue
  let some unfolded ← unfoldDefinition? e | return .continue
  return .visit unfolded.headBeta

-- The nested block that ended in the state of a register read and leaves the register alone: its
-- start, change and `Except`.
meta def History.leaves (history : History) (read : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (listed, _) := registerFile? read | return none
  let some name := read.appArg!.constName? | return none
  (history.keptBy read.appFn!.appArg!).findM? fun (_, c, _) => do
    let some changed ← try some <$> changedRegisters c listed catch _ => pure none | return false
    return !changed.contains name

-- A register a nested block's change does not list, read back across it.
meta def unchangedRegister (history : History) : Simp.Simproc := fun e => do
  let some (listed, law) := registerFile? e | return .continue
  let some (earlier, c, kept) ← history.leaves e | return .continue
  let state := e.appFn!.appArg!
  let register := e.appArg!
  let out ← mkDecideProof (mkNot (← mkAppM ``Membership.mem #[mkApp (mkConst listed) c, register]))
  return .visit { expr := mkApp2 e.appFn!.appFn! earlier register,
                  proof? := mkApp7 (mkConst law) state earlier c kept (← mkEqRefl (mkConst ``Bool.false)) register out }

-- The kernel read back across a nested block whose change does not list it.
meta def unchangedKernel (history : History) : Simp.Simproc := fun e => do
  let some state := e.app1? ``MachineState.kernel | return .continue
  for (earlier, c, kept) in history.keptBy state do
    if (← whnfD (mkApp (mkConst ``Changes.kernel) c)).isConstOf ``Bool.false then
      return .visit { expr := mkApp e.appFn! earlier,
                      proof? := mkApp6 (mkConst ``MachineState.Except.sameKernel) state earlier c kept (← mkEqRefl (mkConst ``Bool.false))
                        (← mkEqRefl (mkConst ``Bool.false)) }
  return .continue

end ReadBack

end Rivet.Internal
