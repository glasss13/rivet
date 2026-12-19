module
public import Rivet.Laws.Division
public import Rivet.Laws.Bits
public import Rivet.Laws.Operands
public import Rivet.Laws.Exchange
public import Rivet.Laws.Vector
public import Rivet.Laws.String
public import Rivet.Laws.Syscalls
public meta import Rivet.Laws.Instructions
public meta import X86.Encode.Portable
public meta import X86User.Abi.Sysno
public meta import Rivet.Machine.State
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
  unless type.isAppOfArity ``Internal.Reaches 4 do
    throwError "{tactic}: goal is not a `Block`"
  return type

namespace Step

private meta def currentState (goal : MVarId) : MetaM Expr := do
  let state := (← blockGoal "rivet_step" goal).getArg! 3
  unless state.isFVar do throwError "rivet_step: the current state must be a variable"
  return state

private meta def fetch (scope : ReadBack.Walk) (state address : Expr) (pc : Nat) : MetaM (X86.Instr × Expr × Expr) := do
  let mut failures := #[]
  for (code, holds) in ← scope.held state do
    match ← Fetch.propose code pc with
    | .ok (op, fetched) =>
      let known ← mkEqRefl (mkApp (mkConst ``expected) fetched)
      return (op, fetched, mkApp6 (mkConst ``Has.ofCode) state code address fetched holds known)
    | .error message => failures := failures.push (code, message)
  match failures with
  | #[] =>
    let start := ((← scope.walk (mkApp (mkConst ``MachineState.code) state)).expr.app1? ``MachineState.code).getD state
    throwError "rivet_step: prove `{start}.Holds code` before stepping."
  | #[(_, message)] => throwError message
  | _ => throwError MessageData.joinSep (failures.toList.map fun (code, message) => m!"{message}, in the code{indentExpr code}") "\n"

meta def branches : List (Name × String × Name × Name) :=
  [(``Contract.jcc, "a conditional jump", `taken, `fallthrough),
   (``Contract.cmpxchgReg, "`cmpxchg`", `exchanged, `failed),
   (``Contract.cmpxchg, "`cmpxchg`", `exchanged, `failed)]

private meta def contractFor (scope : ReadBack.Walk) (state : Expr) (pc : Nat) (op : X86.Instr) (raw : Expr) :
    MetaM (Name × Array Expr) := do
  if let .far .syscall := op then
    let at_ := m!"rivet_step: the instruction at 0x{Fetch.hex pc} is `syscall`"
    let number ← scope.walk (mkApp2 (mkConst ``MachineState.registers) state (mkConst ``Reg.rax))
    let some ⟨_, value⟩ ← getBitVecValue? number.expr
      | throwError "{at_}, and the syscall number in `rax` is unknown{indentExpr number.expr}"
    let number := value.toNat % 2^32
    let some call := X86.User.Sysno.decode number
      | throwError "{at_}, and Rivet does not recognize syscall number {number}"
    let info ← getConstInfoInduct ``X86.User.Sysno
    let contract := Name.str `Rivet.Syscall (info.ctors[call.ctorIdx]!.getString!)
    unless (← getEnv).contains contract do
      throwError "{at_}, and syscall {number} needs a proved `{contract}` rule"
    return (contract, #[])
  let unsupported := m!"rivet_step: no checked rule for {raw} at 0x{Fetch.hex pc}"
  let gpr : X86.Gpr → MetaM Expr
    | .rax => pure (toExpr Reg.rax)
    | .rbx => pure (toExpr Reg.rbx)
    | .rcx => pure (toExpr Reg.rcx)
    | .rdx => pure (toExpr Reg.rdx)
    | .rdi => pure (toExpr Reg.rdi)
    | .rsi => pure (toExpr Reg.rsi)
    | .rbp => pure (toExpr Reg.rbp)
    | .rsp => pure (toExpr Reg.rsp)
    | .r8 => pure (toExpr Reg.r8)
    | .r9 => pure (toExpr Reg.r9)
    | .r10 => pure (toExpr Reg.r10)
    | .r11 => pure (toExpr Reg.r11)
    | .r12 => pure (toExpr Reg.r12)
    | .r13 => pure (toExpr Reg.r13)
    | .r14 => pure (toExpr Reg.r14)
    | .r15 => pure (toExpr Reg.r15)
    | _ => throwError unsupported
  let xmm (v : X86.VReg) : MetaM Expr := do
    let info ← getConstInfoInduct ``Xmm
    let some name := info.ctors[v.toNat]? | throwError unsupported
    return mkConst name
  let vector (op : Expr) (dst src : X86.VReg) : MetaM (Name × Array Expr) := do
    return (``Contract.xmm, #[op, ← xmm dst, ← xmm src])
  let operand {sz : X86.Size} : X86.Insn.RegMemImm sz → MetaM Expr
    | .reg (.low x) => do pure (mkApp (mkConst ``Input.reg) (← gpr x))
    | .imm n => pure (mkApp (mkConst ``Input.imm) (toExpr (n.setWidth 64 : BitVec 64)))
    | _ => throwError unsupported
  let address : X86.Insn.Address → MetaM Expr
    | ⟨.ds, .rip, d, .b64⟩ => pure (mkApp (mkConst ``Displacement.relative) (toExpr d))
    | ⟨.ds, .regs none none, d, .b64⟩ => pure (mkApp (mkConst ``Displacement.absolute) (toExpr d))
    | ⟨.ds, .regs none (some i), d, .b64⟩ => do
      return mkApp3 (mkConst ``Displacement.scaled) (← gpr i.reg) (toExpr i.scale) (toExpr d)
    | ⟨.ss, .regs (some b) idx, d, .b64⟩ | ⟨.ds, .regs (some b) idx, d, .b64⟩ => do
      let some i := idx | return mkApp2 (mkConst ``Displacement.plain) (← gpr b) (toExpr d)
      return mkApp4 (mkConst ``Displacement.indexed) (← gpr b) (← gpr i.reg) (toExpr i.scale) (toExpr d)
    | _ => throwError unsupported
  let wide : X86.Size → MetaM Name
    | .b32 => pure ``X86.Size32Up.b32
    | .b64 => pure ``X86.Size32Up.b64
    | _ => throwError unsupported
  let size : X86.Size → Name
    | .b8 => ``X86.Size.b8
    | .b16 => ``X86.Size.b16
    | .b32 => ``X86.Size.b32
    | .b64 => ``X86.Size.b64
  let width : X86.Size → Name
    | .b8 => ``Width.byte
    | .b16 => ``Width.word
    | .b32 => ``Width.dword
    | .b64 => ``Width.qword
  let word : X86.Size16Up → Name
    | .b16 => ``X86.Size16Up.b16
    | .b32 => ``X86.Size16Up.b32
    | .b64 => ``X86.Size16Up.b64
  let regImm {sz : X86.Size} : X86.Insn.RegImm sz → MetaM Expr
    | .reg g => operand (sz := sz) (.reg g)
    | .imm v => operand (sz := sz) (.imm v)
  let signed : X86.Insn.Sign → Name
    | .signed => ``X86.Insn.Sign.signed
    | .unsigned => ``X86.Insn.Sign.unsigned
  let source {sz : X86.Size} : X86.Insn.RegMem sz → MetaM Expr
    | .reg (.low g) => do pure (mkApp (mkConst ``Source.reg) (← gpr g))
    | .mem addr => do pure (mkApp (mkConst ``Source.mem) (← address addr))
    | _ => throwError unsupported
  let indirect (rule : Name) (t : X86.Insn.Tracking) (src : X86.Insn.RegMem .b64) : MetaM (Name × Array Expr) := do
    let tracking := match t with
      | .tracked => ``X86.Insn.Tracking.tracked
      | .noTrack => ``X86.Insn.Tracking.noTrack
    return (rule, #[mkConst tracking, ← source src])
  let lock : X86.Insn.Lock → Expr
    | .locked => mkConst ``X86.Insn.Lock.locked
    | .unlocked => mkConst ``X86.Insn.Lock.unlocked
  let part {sz : X86.Size} : X86.Insn.Reg sz → MetaM Expr
    | .low r => do return mkApp2 (mkConst ``Part.low) (mkConst (size sz)) (← gpr r)
    | .high r => pure (mkApp (mkConst ``Part.high) (toExpr r))
  let binary (regRule readRule writeRule : Name) (sz : X86.Size) (kind : Name)
      (args : X86.Insn.RmwOperands sz) : MetaM (Name × Array Expr) := do
    let fixed := #[mkConst (size sz), mkConst kind]
    match args with
    | .reg r (.mem addr) => return (readRule, fixed ++ #[← part r, ← address addr])
    | .reg r src => return (regRule, fixed ++ #[← part r, ← operand src])
    | .mem l addr src => return (writeRule, fixed ++ #[lock l, ← address addr, ← regImm src])
  match op with
  | .string ⟨.stos .once, sz, .b64⟩ => return (``Contract.stos, #[mkConst (width sz)])
  | .string ⟨.movs .ds .once, sz, .b64⟩ => return (``Contract.movs, #[mkConst (width sz)])
  | .string ⟨.stos .counted, sz, .b64⟩ | .string ⟨.movs .ds .counted, sz, .b64⟩ =>
    let count ← scope.walk (mkApp2 (mkConst ``MachineState.registers) state (mkConst ``Reg.rcx))
    unless (← getBitVecValue? count.expr).any (·.2.toNat == 0) do throwError unsupported
    let copy := match op with | .string ⟨.movs .., _, _⟩ => true | _ => false
    return (``Contract.emptyString, #[toExpr copy,mkConst (size sz)])
  | .simdMove (.movFromInt .legacy lane dst (.reg src)) =>
    return (``Contract.movd, #[mkConst (← wide lane.size), ← xmm dst, ← gpr src])
  | .simdMove (.mov align lane .legacy dst (.mem addr)) =>
    return (``Contract.loadXmm, #[toExpr align, toExpr lane, ← xmm dst, ← address addr])
  | .simdMove (.movStore align lane .legacy addr src) =>
    return (``Contract.storeXmm, #[toExpr align, toExpr lane, ← xmm src, ← address addr])
  | .simdMove (.mov align lane .legacy dst (.reg src)) =>
    vector (mkApp2 (mkConst ``VectorOp.copy) (toExpr align) (toExpr lane)) dst src
  | .simdInt (.binary .pxor .b64 (.vec (.legacy dst (.reg src)))) =>
    vector (mkConst ``VectorOp.pxor) dst src
  | .simdInt (.floatLogic .xor .single (.legacy dst (.reg src))) =>
    vector (mkConst ``VectorOp.xorps) dst src
  | .simdShuffle (.unpck .low .b8 (.vec (.legacy dst (.reg src)))) =>
    vector (mkConst ``VectorOp.punpcklbw) dst src
  | .simdShuffle (.shuffle op (.vec (.legacy dst (.reg src))) order) =>
    let kind ← match op with
      | .pshufd => pure ``VectorOp.pshufd
      | .pshuflw => pure ``VectorOp.pshuflw
      | _ => throwError unsupported
    vector (mkApp (mkConst kind) (toExpr (order : BitVec 8))) dst src
  | .exchange (.cmpxchg sz (.reg (.low dst)) (.low src)) =>
    return (``Contract.cmpxchgReg, #[mkConst (size sz), ← gpr dst, ← gpr src])
  | .exchange (.cmpxchg sz (.mem l addr) (.low src)) =>
    return (``Contract.cmpxchg, #[mkConst (size sz), lock l, ← address addr, ← gpr src])
  | .stack (.leave .b64) => return (``Contract.leave, #[])
  | .arithmetic (.div sign sz src .set) =>
    return (``Contract.div, #[mkConst (signed sign), mkConst (← wide sz), ← source src])
  | .arithmetic (.not sz (.inPlace (.mem l addr))) =>
    return (``Contract.notStore, #[mkConst (size sz), lock l, ← address addr])
  | .arithmetic (.not sz (.inPlace (.reg r))) =>
    return (``Contract.not, #[mkConst (size sz), ← part r])
  | .arithmetic (.withCarry op sz (.inPlace args)) =>
    let kind := match op with
      | .adc => ``X86.Insn.CarryOp.adc
      | .sbb => ``X86.Insn.CarryOp.sbb
    binary ``Contract.carry ``Contract.carryMem ``Contract.carryStore sz kind args
  | .move (.cwd sz) => return (``Contract.cwd, #[mkConst (word sz)])
  | .bitOps (.countZeros .low sz dst src .set) =>
    return (``Contract.tzcnt, #[mkConst (word sz), ← gpr dst, ← source src])
  | .bitOps (.scan start sz dst src) =>
    let half := match start with
      | .low => ``X86.Insn.Half.low
      | .high => ``X86.Insn.Half.high
    return (``Contract.scan, #[mkConst half, mkConst (word sz), ← gpr dst, ← source src])
  | .bitOps (.bt sz (.reg (.low g)) idx) =>
    return (``Contract.bt, #[mkConst (word sz), ← gpr g, ← regImm idx])
  | .bitOps (.setcc c (.mem addr)) =>
    if usesParity c then throwError unsupported
    return (``Contract.setccMem, #[toExpr c, ← mkEqRefl (toExpr false), ← address addr])
  | .bitOps (.setcc c (.reg r)) =>
    if usesParity c then throwError unsupported
    return (``Contract.setcc, #[toExpr c, ← mkEqRefl (toExpr false), ← part r])
  | .move (.cmovcc c sz (.inPlace r) q) =>
    if usesParity c then throwError unsupported
    return (``Contract.cmovcc, #[toExpr c, ← mkEqRefl (toExpr false), mkConst (word sz), ← gpr r, ← source q])
  | .move (.lea sz r addr) =>
    return (``Contract.leaReg, #[mkConst (word sz), ← gpr r, ← address addr])
  | .cet .endbr64 => return (``Contract.endbr64, #[])
  | .move .nop => return (``Contract.nop, #[])
  | .arithmetic (.cmp sz (.mem addr src)) =>
    return (``Contract.compare, #[mkConst (size sz), mkApp (mkConst ``Comparison.left) (← regImm src), ← address addr])
  | .arithmetic (.cmp sz (.reg (.low r) (.mem addr))) =>
    return (``Contract.compare, #[mkConst (size sz), mkApp (mkConst ``Comparison.right) (← gpr r), ← address addr])
  | .arithmetic (.cmp sz (.reg (.low r) src)) => return (``Contract.cmp, #[mkConst (size sz), ← gpr r, ← operand src])
  | .arithmetic (.unary op sz (.inPlace dst) .set) =>
    let w := size sz
    let kind := match op with
      | .inc => ``X86.Insn.UnaryOp.inc
      | .dec => ``X86.Insn.UnaryOp.dec
      | .neg => ``X86.Insn.UnaryOp.neg
    match dst with
    | .reg (.low r) => return (``Contract.unary, #[mkConst w, mkConst kind, ← gpr r])
    | .mem l addr => return (``Contract.unaryStore, #[mkConst w, mkConst kind, lock l, ← address addr])
    | _ => throwError unsupported
  | .arithmetic (.test sz (.mem addr) src) =>
    return (``Contract.testMem, #[mkConst (size sz), ← address addr, ← regImm src])
  | .arithmetic (.test sz (.reg r) src) =>
    return (``Contract.test, #[mkConst (size sz), ← part r, ← regImm src])
  | .shift (.shift op sz (.inPlace (.reg (.low r))) count .set) =>
    let kind := match op with
      | .shl => ``X86.Insn.ShiftOp.shl
      | .shr => ``X86.Insn.ShiftOp.shr
      | .sar => ``X86.Insn.ShiftOp.sar
      | .rol => ``X86.Insn.ShiftOp.rol
      | .ror => ``X86.Insn.ShiftOp.ror
    let arg := match count with
      | .cl => mkConst ``X86.Insn.ShiftCount.cl
      | .imm n => mkApp (mkConst ``X86.Insn.ShiftCount.imm) (toExpr (n : BitVec 8))
    return (``Contract.shift, #[mkConst (size sz), mkConst kind, ← gpr r, arg])
  | .arithmetic (.mul sign sz src .set) =>
    return (``Contract.mul, #[mkConst (signed sign), mkConst (← wide sz), ← source src])
  | .arithmetic (.imul sz (.inPlace dst) src .set) =>
    return (``Contract.imul, #[mkConst (word sz), ← gpr dst, ← source src, toExpr (none : Option (BitVec 64))])
  | .arithmetic (.imulImm sz dst src n .set) =>
    return (``Contract.imul, #[mkConst (word sz), ← gpr dst, ← source src, toExpr (some (n.setWidth 64 : BitVec 64))])
  | .arithmetic (.alu op sz (.inPlace args) .set) =>
    let kind := match op with
      | .add => ``X86.Insn.AluOp.add
      | .sub => ``X86.Insn.AluOp.sub
      | .and => ``X86.Insn.AluOp.and
      | .or => ``X86.Insn.AluOp.or
      | .xor => ``X86.Insn.AluOp.xor
    binary ``Contract.alu ``Contract.aluMem ``Contract.aluStore sz kind args
  | .move (.extend sign dst r width src) =>
    let sz := match width with
      | .b8 => ``X86.Size32Down.b8
      | .b16 => ``X86.Size32Down.b16
      | .b32 => ``X86.Size32Down.b32
    let args := #[mkConst (signed sign), mkConst (word dst), mkConst sz]
    match src with
    | .reg q => return (``Contract.extend, args ++ #[← gpr r, ← part q])
    | .mem addr =>
      return (``Contract.load, #[mkAppN (mkConst ``Load.extend) args, ← gpr r, ← address addr])
  | .stack (.push .b64 (.mem addr)) => return (``Contract.pushMem, #[← address addr])
  | .stack (.push .b64 src) => return (``Contract.push, #[← operand src])
  | .stack (.pop .b64 (.reg (.low r))) => return (``Contract.pop, #[← gpr r])
  | .branch (.callIndirect t .b64 src) => indirect ``Contract.indirectCall t src
  | .branch (.jmpIndirect t .b64 src) => indirect ``Contract.indirectJump t src
  | .branch (.call .b64 d) => return (``Contract.call, #[toExpr d])
  | .branch (.jmp .b64 d) => return (``Contract.jump, #[toExpr d])
  | .branch (.ret .b64 _) => return (``Contract.ret, #[])
  | .branch (.jcc c .b64 d) =>
    if usesParity c then throwError unsupported
    return (``Contract.jcc, #[toExpr c, ← mkEqRefl (toExpr false), toExpr d])
  | .move (.mov .b64 (.reg (.low x) (.mem ⟨.fs,.regs none none,d,.b64⟩))) =>
    return (``Contract.loadFS, #[← gpr x,toExpr d])
  | .move (.mov sz (.mem addr src)) =>
    return (``Contract.store, #[mkConst (width sz),← regImm src,← address addr])
  | .move (.mov sz (.reg (.low x) (.mem addr))) =>
    return (``Contract.load, #[mkApp (mkConst ``Load.copy) (mkConst (size sz)), ← gpr x, ← address addr])
  | .move (.mov sz (.reg r src)) =>
    return (``Contract.mov, #[mkConst (size sz), ← part r, ← operand src])
  | _ => throwError unsupported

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

meta def noAddress (tactic : String) (state : Expr) : MetaM MessageData := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    for (_, part) in ← ReadBack.parts decl.toExpr decl.type do
      let some (_, lhs, rhs) := part.eq? | continue
      unless lhs.isAppOfArity ``MachineState.status 1 && lhs.appArg! == state do continue
      if rhs.isAppOfArity ``ExecutionStatus.exited 1 then
        return m!"{tactic}: the program has exited:{indentExpr part}\nNothing runs after that. End the block: \
          `exact Block.done`."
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

-- Name each store before the new state so later facts can share its memory expression.
private meta def nameMemory (goal : MVarId) (state fact : FVarId) (pc : Nat) (operation : Expr) : MetaM MVarId := goal.withContext do
  let some (_, _, value) := (← instantiateMVars (← fact.getType)).eq? | return goal
  unless value.isAppOfArity ``Memory.storeBytes 4 do return goal
  let lctx ← getLCtx
  let name (i : Nat) := Name.mkSimple s!"m{i.toSubscriptString}"
  let mut i := 1
  while lctx.usesUserName (name i) || lctx.usesUserName ((name i).appendAfter "_def") do i := i + 1
  let (reverted, goal) ← goal.revert #[state]
  let goal ← goal.assertExt (name i) (mkConst ``Memory) value ((name i).appendAfter "_def")
  let (memory, goal) ← goal.intro1P
  let (definition, goal) ← goal.intro1P
  let goal ← goal.withContext do
    let proof := mkApp3 (mkConst ``StoredBy.intro) (.fvar memory) (mkNatLit pc) operation
    let marker : Hypothesis := { userName := ← mkFreshUserName `mark, type := ← inferType proof, value := proof, kind := .implDetail }
    return (← goal.assertHypotheses #[marker]).2
  let (fresh, goal) ← goal.introNP reverted.size
  goal.withContext do
    let fact := fresh[reverted.idxOf fact]!
    let result ← goal.replace fact (← mkEqTrans (.fvar fact) (← mkEqSymm (.fvar definition)))
    return result.mvarId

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

private meta def discharge (scope : ReadBack.Walk) (pc : Nat) (goal : MVarId) : TacticM (Option MVarId) := do
  let tag ← goal.getTag
  let type ← instantiateMVars (← goal.getType)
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
    if (← withReducible (observing? g.applyRfl)).isSome then return true
    if ← withReducible g.assumptionCore then return true
    return ← closes (← `(tactic| decide)) g
  if ← plain reduced then return none
  let some named ← scope.readBack reduced | return none
  named.setTag tag
  if ← plain named then return none
  let shown ← named.withContext do instantiateMVars (← named.getType)
  if shown.isAppOfArity ``Or 2 then
    if ← closes (← `(tactic| first | exact Or.inl (by assumption) | exact Or.inr (by assumption))) named then
      return none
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
  #[``MachineState.writeRegister, ``MachineState.writeMemory].foldlM SimpTheorems.addDeclToUnfold {}

open Step in
private meta def Step.run (scope : ReadBack.Walk) (writes : SimpTheorems) (named? condition? : Option Name)
    (target? : Option Nat := none) (advanced := false) : TacticM Bool := withMainContext do
  let old ← currentState (← getMainGoal)
  let some (written, pc, location) ← currentPc old | throwError (← noAddress "rivet_step" old)
  reporting m!"rivet_step, at the instruction at 0x{Fetch.hex pc}" do
  -- Keep the program counter literal across steps, including at a named entry point.
  let (address, location) ← if (← getBitVecValue? written).isSome then pure (written, location) else do
    let address := toExpr (BitVec.ofNat 64 pc)
    let status := mkApp (mkConst ``MachineState.status) old
    pure (address, ← mkExpectedTypeHint location (← mkEq status (mkApp (mkConst ``ExecutionStatus.running) address)))
  let mainGoal ← getMainGoal
  let (candidate, operation, instructionProof) ← try fetch scope old address pc catch error =>
    let some target := target? | throw error
    throwError "{error.toMessageData}\nThe requested endpoint was 0x{Fetch.hex target}."
  let (name, operands) ← contractFor scope old pc candidate operation
  let branch? := branches.find? (·.1 == name)
  let transfer? := if name == ``Syscall.write then some ("write", `written)
    else if name == ``Syscall.mmap then some ("mmap", `mapped)
    else if name == ``Syscall.read then some ("read", `read)
    else if name == ``Syscall.lseek then some ("lseek", `sought)
    else if name == ``Syscall.fadvise64 then some ("fadvise64", `advised)
    else none
  let splitHint (yes no : Name) :=
    let before := if advanced then m!"`rivet_step to 0x{Fetch.hex pc}`, then " else m!""
    let step := match named?, target? with
      | some name, none => m!"`rivet_step as {name} if h`"
      | _, _ => m!"`rivet_step if h`"
    m!"Use {before}{step}. The cases are `{yes}` and `{no}`."
  if let (some (call, tag), none) := (transfer?, condition?) then
    throwError "rivet_step: the `{call}` syscall at 0x{Fetch.hex pc} may fail.\n{splitHint tag `failed}"
  if let some condition := condition? then
    unless branch?.isSome || transfer?.isSome do
      throwError "rivet_step: `{operation}` at 0x{Fetch.hex pc} does not branch. Remove `if {condition}`."
  let mut unsolved : Array MVarId := #[]
  let pending := (← getGoals).filter (· != mainGoal)
  let outer := (← whnfR (← instantiateMVars (← mainGoal.getType))).getAppArgs.extract 0 3
  let (proof, goals) ← instantiate (← sequenceRule name) (outer ++ #[address] ++ operands ++ #[old])
  let mut continuations := #[]
  for side in goals do
    match ← side.getTag with
    | `rivet_continue =>
      side.setTag (← mainGoal.getTag)
      let (ids, branch) ← side.introNP (getIntrosSize (← instantiateMVars (← side.getType)))
      let ctx := (← branch.getDecl).lctx
      let some code := ids.find? (fun id => (ctx.get! id).userName == `rivet_fact_code) | unreachable!
      let path? := ids.find? (fun id => (ctx.get! id).userName == `rivet_fact_path)
      continuations := continuations.push (branch, code, path?)
    | `decoded =>
      unless ← closes (← `(tactic| decide +kernel)) side do
        throwError "rivet_step: the x86 model did not certify {operation} at 0x{Fetch.hex pc}"
    | `location => side.assign location
    | `fetched =>
      -- Matching the instruction evidence also fixes the length in the postcondition.
      unless ← isDefEq (← side.getType) (← inferType instructionProof) do
        throwError "rivet_step: unexpected instruction at {pc}"
      side.assign instructionProof
    | _ =>
      if let some remaining ← discharge scope pc side then unsolved := unsolved.push remaining
  let mut decidedBranch? : Option (Bool × Expr) := none
  let mut test? : Option Expr := none
  if let some (_, what, yes, no) := branch? then
    let (goal, _, _) := continuations[0]!
    let block ← goal.withContext do whnfR (← instantiateMVars (← goal.getType))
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
  mainGoal.assign proof
  if let some test := test? then
    let (goal, code, _) := continuations[0]!
    let (yes, no) ← goal.byCases test
    continuations := #[(yes.mvarId, code, some yes.fvarId), (no.mvarId, code, some no.fvarId)]
  let fields := getStructureFields (← getEnv) ``MachineState
  let stepped ← continuations.mapIdxM fun i (goal, codeId, path?) => goal.withContext <|
    withLocalDeclD `rivet_next (mkConst ``MachineState) fun state => do
    let block ← whnfR (← instantiateMVars (← goal.getType))
    let result := block.getArg! 3
    let (update, selected?) ← if branch?.isSome then do
      let (taken, path) ← match decidedBranch? with
        | some choice => pure choice
        | none => pure (i == 0, .fvar path?.get!)
      let_expr ite ty test inst yes no := result | unreachable!
      let law := if taken then ``ite_eq_left else ``ite_eq_right
      let eq := mkApp6 (mkConst law [Level.one]) test inst path ty yes no
      pure (if taken then yes else no, some eq)
    else pure (result, none)
    -- Expand register aliases before a write captures them in its decidability instance.
    let ctx := scope.context.setSimpTheorems (scope.context.simpTheorems.push writes)
    let mut updates : Simp.State := {}
    let mut projections : Array Hypothesis := #[]
    for (field, i) in fields.zipIdx do
      let proj := mkConst (`Rivet.MachineState ++ field)
      let rhs := (← projectCore? update i).getD (mkApp proj update)
      let (expanded, next) ← if rhs == mkApp proj old then
          pure (({ expr := rhs } : Simp.Result), updates)
        else simpCore rhs ctx scope.reductions (s := updates)
      updates := ReadBack.caches next
      let lhs := mkApp proj state
      let result ← expanded.mkEqTrans (← checkpoint scope old lhs expanded.expr)
      projections := projections.push {
        userName := field, type := ← mkEq lhs result.expr
        value := ← result.getProof }
    let code := mkFVar codeId
    let some (_, _, rhs) := (← inferType code).eq? | unreachable!
    let kept ← match selected? with
      | none => pure code
      | some eq => mkEqTrans (← mkEqSymm (← mkCongrArg (mkConst ``MachineState.code) eq)) code
    let lhs := mkApp (mkConst ``MachineState.code) state
    let result ← checkpoint scope old lhs rhs
    projections := projections.push {
      userName := `code
      type := ← mkEq lhs result.expr
      value := ← mkEqTrans kept (← result.getProof' rhs) }
    let mut replaced := #[state.fvarId!, codeId]
    if let some id := path? then
      let path ← id.getDecl
      let result ← scope.walk path.type
      let proof ← mkEqMP (← result.getProof' path.type) path.toExpr
      projections := projections.push { userName := condition?.getD path.userName, type := result.expr, value := proof }
      replaced := replaced.push id
    let target := mkApp block.appFn! state
    let premises := projections.foldr (init := target) fun h body => mkForall h.userName .default h.type body
    let signature ← mkForallFVars #[state] premises
    let rule ← mkFreshExprSyntheticOpaqueMVar signature (← goal.getTag)
    let applied := mkAppN (mkApp (.bvar 0) update) (projections.map (·.value))
    let applied := Expr.letE `next signature rule applied false
    goal.assign (← match selected? with
      | none => pure applied
      | some eq => mkEqMPR (← mkCongrArg block.appFn! eq) applied)
    let (ids, goal) ← rule.mvarId!.introNP (projections.size + 1)
    return (← dropStates goal scope.history replaced, ids)
  let mut finished := #[]
  let mut reached := false
  for ((goal, ids), index) in stepped.zipIdx do
    let state := mkFVar ids[0]!
    goal.setFVarType state.fvarId! (mkAnnotation `Rivet.Step.state (mkConst ``MachineState))
    if let some target := target? then
      let some (_, pc, _) ← goal.withContext (currentPc state)
        | throwError (← goal.withContext (noAddress "rivet_step to" state))
      reached := pc == target
    let named? := if target?.isNone || reached then named? else none
    let finalName ← named?.elim (mkFreshUserName `s) pure
    let lctx ← goal.withContext getLCtx
    let mut renamed := lctx.setUserName state.fvarId! finalName
    for field in fields.push `code, fact in ids.extract 1 ids.size do
      renamed := renamed.setUserName fact (← match named? with
        | some state => pure (state.appendAfter s!"_{field}")
        | none => mkFreshUserName `h)
    if let (some (_, _, yes, no), some _) := (branch?, test?) then goal.setTag (if index == 0 then yes else no)
    if let some (_, tag) := transfer? then goal.setTag (if index == 0 then tag else `failed)
    goal.modifyLCtx fun _ => renamed.foldl (init := { auxDeclToFullName := renamed.auxDeclToFullName }) LocalContext.addDecl
    let goal ← nameMemory goal state.fvarId! ids[fields.idxOf `memory + 1]! pc operation
    finished := finished.push goal
  setGoals (finished.toList ++ unsolved.toList ++ pending)
  return reached

@[tactic rivetStep] meta def Step.evalRivetStep : Tactic := fun stx => do
  let name? (arg : Syntax) := if arg.getNumArgs > 0 then some arg[1].getId else none
  discard <| run (← ReadBack.Walk.make (← getMainGoal)) (← writeTheorems) (name? stx[1]) (name? stx[2])

syntax (name := rivetStepTo) "rivet_step" &" to " term (" as " ident)? : tactic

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
  let pending := (← getGoals).erase goal
  let writes ← writeTheorems
  let mut scope ← ReadBack.Walk.make goal
  repeat
    if ← run scope writes named? none (some target) ((← getMainGoal) != goal) then
      return ← closeStep goal ((← getGoals).filter (!pending.contains ·)).toArray
    scope ← ReadBack.Walk.make (← getMainGoal) (prior? := some scope)

end Rivet.Internal
end
