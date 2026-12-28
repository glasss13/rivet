module
public import Rivet.Tactics.Fetch
public import Rivet.Laws.Files
public import Rivet.Tactics.Places
public meta import Lean.Elab.Tactic.Simp
-- Trace a read back to the last write or block that could have changed its value.
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

namespace Step

meta def findPc? (state : Expr) : MetaM (Option (Expr × Nat × Expr)) := do
  let stepped ← ReadBack.isStepState state
  if let some proof := (← getLCtx).findDeclRev? fun decl =>
      if stepped && decl.type.eq?.any (fun (_, lhs, _) =>
        lhs.isAppOfArity ``MachineState.status 1 && lhs.appArg! == state) then some decl else none then
    let some (_, _, rhs) := proof.type.eq? | return none
    if let some address := rhs.app1? ``ExecutionStatus.running then
      if let some pc ← Fetch.addressValue? address then return (address, pc, proof.toExpr)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    for (proof, part) in ← ReadBack.parts decl.toExpr decl.type do
      let some (_, lhs, rhs) := part.eq? | continue
      unless lhs.isAppOfArity ``MachineState.status 1 && lhs.appArg! == state do continue
      unless rhs.isAppOfArity ``ExecutionStatus.running 1 do continue
      let address := rhs.appArg!
      if let some pc ← Fetch.addressValue? address then return (address, pc, proof)
  return none

end Step

namespace ReadBack

meta def describe (state : Expr) : MetaM MessageData := do
  if let some id := state.fvarId? then
    unless ((← getLCtx).get! id).userName.hasMacroScopes do return m!"`{state}`"
  if let some (_, pc, _) ← Step.findPc? state then return m!"the state at 0x{Fetch.hex pc}"
  return m!"an unnamed state"

meta def describeStore (history : History) (memory length base : Expr) : MetaM MessageData := do
  let mut by_ := m!""
  if let some (address, operation) := history.instructions[memory]? then
    if let some pc ← getNatValue? address then by_ := m!" by `{operation}` at 0x{Fetch.hex pc}"
  return m!"the store of {length} bytes{by_}, to{indentExpr base}\n"

meta def store? (history : History) (memory : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let (stored, fact?) ← match memory with
    | .fvar name => match history.stores[name]? with
      | some (stored, fact) => pure (stored, some fact)
      | none => return none
    | _ => pure (memory, none)
  let_expr Memory.storeBytes earlier base length bytes := stored | return none
  return some (earlier, base, length, bytes, ← fact?.elim (mkEqRefl memory) pure)

-- A failed disjointness proof alone does not establish overlap.
private meta def overlap (a b : Expr) : MetaM Bool := do
  let size (r : Expr) : MetaM (Option Nat) := do
    let some (n, _) ← Places.length? r | return none
    getNatValue? n
  let n ← size a
  let m ← size b
  if n == some 0 || m == some 0 then return false
  if n.isSome && (← Places.inside? a b).isSome then return true
  if m.isSome && (← Places.inside? b a).isSome then return true
  let (some n, some m) := (n, m) | return false
  let (some (p, _), some (q, _)) := (← Places.start? a, ← Places.start? b) | return false
  let some (distance, _) ← Places.between? p q | return false
  return distance < m || 2^64 - distance < n

meta structure Walk where
  history : History
  context : Simp.Context
  reductions : Simp.SimprocsArray
  candidates : Std.HashMap Expr (Array (Nat × Expr × Expr × Expr))
  count : Nat
  fields : Array (Expr × Expr)
  readPlaces : IO.Ref (Std.HashMap (Expr × Expr) (Array (Expr × Expr)))
  regions : IO.Ref (Std.HashMap (Expr × Expr) (Expr × Option Expr))
  apartness : IO.Ref (Std.HashMap (Expr × Expr) (Option Expr))
  loaded : Array (Expr × Expr × Expr)
  concrete : Array (Expr × Option Expr × Expr × Expr)
  placeCache : IO.Ref (Option (Array (Expr × Expr)))
  answers : IO.Ref (Std.HashMap Nat Simp.State)
  used : IO.Ref (Array (Expr × Expr × Expr))
  skipped : IO.Ref (Array (Expr × Expr × MessageData))
  facts : Array FVarId

meta initialize lastWalk : EnvExtension (Option Walk) ← registerEnvExtension (pure none) (asyncMode := .local)

meta def caches (s : Simp.State) : Simp.State :=
  { cache := s.cache.switch, congrCache := s.congrCache, dsimpCache := s.dsimpCache }

-- Index path reads by operation and file facts by table. The key can itself be a register or memory read.
private meta def keyedRead (e : Expr) : Bool :=
  e.isAppOfArity ``readPath 2 ||
  [``FileSystem.descriptors, ``FileSystem.opens, ``FileSystem.contents, ``FileSystem.names, ``FileSystem.unread].any (e.isAppOfArity · 2) &&
    (e.getArg! 0).isAppOfArity ``MachineState.files 1

private meta def bucket (lhs : Expr) :=
  if lhs.isAppOfArity ``readLittleEndian 3 || lhs.isAppOfArity ``readSlice 3 then lhs.getArg! 0
  else if lhs.isAppOfArity ``readPath 2 then lhs.getAppFn
  else if keyedRead lhs then lhs.appFn!
  else lhs

meta def allRegions (c : Expr) (listed : Name) (motive : Expr) (each : Expr → MetaM (Option Expr)) : MetaM (Expr ⊕ Expr) := do
  let regionType := mkConst ``Region
  let mut proof ← mkAppOptM ``List.forall_mem_nil #[regionType, motive]
  let mut rest ← mkListLit regionType []
  for region in (← listItems (mkApp (mkConst listed) c)).reverse do
    let some holds ← each (← instantiateMVars region) | return .inr region
    proof ← mkAppM ``Iff.mpr #[← mkAppOptM ``List.forall_mem_cons #[regionType, motive, region, rest],
      ← mkAppM ``And.intro #[← mkExpectedTypeHint holds (mkApp motive region), proof]]
    rest ← mkAppM ``List.cons #[region, rest]
  return .inl proof

meta def moves (history : History) (memory : Expr) : Bool :=
  match memory with
  | .fvar name => history.stores.contains name
  | _ => match memory.app1? ``MachineState.memory with
    | some state => mentions state history.later.contains
    | none => memory.isAppOfArity ``Memory.storeBytes 4

meta def location? (e : Expr) : Option Expr :=
  let register (e : Expr) := (registerFile? e).isSome && (e.getArg! 1).isConst
  if register e then some (e.getArg! 0)
  else if e.isAppOfArity ``BitVec.setWidth 3 && register (e.getArg! 2) then some ((e.getArg! 2).getArg! 0)
  else if e.isAppOfArity ``readLittleEndian 3 || e.isAppOfArity ``readSlice 3 then some (e.getArg! 0)
  else if e.isAppOfArity ``readPath 2 then some (e.getArg! 0)
  else if keyedRead e then some (e.getArg! 0).appArg!
  else if [``MachineState.status, ``MachineState.zeroFlag, ``MachineState.carryFlag, ``MachineState.signFlag,
      ``MachineState.overflowFlag, ``MachineState.kernel, ``MachineState.files].any (e.isAppOfArity · 1) then some e.appArg!
  else none

meta def memo [BEq α] [Hashable α] (ref : IO.Ref (Std.HashMap α β)) (key : α) (compute : MetaM β) : MetaM β := do
  if let some hit := (← ref.get)[key]? then return hit
  let result ← compute
  ref.modify (·.insert key result)
  return result

private meta def evalBytes? (src : Expr) (addrVal : BitVec 64) (n : Nat) (partial_ : Bool) :
    MetaM (Option (Array Nat × Expr)) := do
  if src.hasFVar || src.hasMVar then return none
  let some bytes ← withTransparency .all do
      let mut bytes : Array Nat := #[]
      for offset in [:n] do
        let mut found ← whnf (mkApp src (toExpr (BitVec.ofNat 64 ((addrVal.toNat + offset) % 2^64))))
        if partial_ then
          if found.isAppOfArity ``Option.some 2 then found := found.getArg! 1 else return none
        let some b ← getNatValue? (← whnf (mkApp2 (mkConst ``Fin.val) (mkNatLit 256) found)) | return none
        bytes := bytes.push b
      return some bytes
    | return none
  return some (bytes, toExpr (bytes.toList.map (Fin.ofNat 256)))

meta structure Span where
  set : Expr
  misses? (before region : Expr) : MetaM (Option Expr)
  mapped? (kernel : Expr) : MetaM (Option Expr)
deriving Nonempty

meta inductive Stop
  | unknown
  | unplaced (store : MetaM MessageData)
  | writes (store : MetaM MessageData) (region : Expr)
  | changes (state region : Expr)
  | remaps (state region : Expr)
  | mayMap (state : Expr)

mutual
meta partial def Walk.apart (w : Walk) (a b : Expr) : MetaM (Option Expr) :=
  memo w.apartness (a, b) do Places.apart? (← w.places) a b

meta partial def Walk.placements (w : Walk) (p n : Expr) : MetaM (Array (Expr × Expr)) :=
  memo w.readPlaces (p, n) do Places.places (← w.places) p n

meta partial def Walk.step (w : Walk) (span : Span) (value : Expr) : MetaM (Except Stop (Expr × Expr)) := do
  let kernel := (← inferType value).isConstOf ``Kernel
  let field := if kernel then ``MachineState.kernel else ``MachineState.memory
  let contents (value : Expr) := if kernel then mkApp (mkConst ``Kernel.access) value else value
  let type ← if kernel then pure (mkConst ``Access) else mkAppM ``Fin #[mkNatLit 256]
  let equal (earlier fact : Expr) : MetaM (Expr × Expr) := return (earlier, mkApp5 (mkConst ``Unchanged.of_eq) type span.set
    (contents earlier) (contents value) (← if kernel then mkCongrArg (mkConst ``Kernel.access) fact else pure fact))
  if let some (earlier, fact) := w.history.equations[value]? then return .ok (← equal earlier fact)
  if let some (earlier, target) := value.app2? ``Kernel.setBreak then
    return .ok (earlier, mkApp5 (mkConst ``Unchanged.of_eq) type span.set (contents earlier) (contents value)
      (mkApp2 (mkConst ``Kernel.setBreak_access) earlier target))
  let write? ← match value.app4? ``Kernel.setAccess with
    | some (earlier, base, length, access) =>
      pure (some (earlier, base, length, mkLambda `address .default (mkApp (mkConst ``BitVec) (mkNatLit 64)) access, ← mkEqRefl (contents value)))
    | none => store? w.history value
  if let some (earlier, base, length, written, fact) := write? then
    let places ← w.placements base length
    for (r, placed) in places do
      let some misses ← span.misses? earlier r | continue
      return .ok (earlier, mkAppN (mkConst ``Unchanged.write)
        #[type, span.set, contents earlier, written, contents value, r, base, length, placed, misses, fact])
    let store := describeStore w.history value length base
    return .error (match places[0]? with | some (r, _) => .writes store r | none => .unplaced store)
  let some state := value.app1? field | return .error .unknown
  let mut stop := none
  for (earlier, c, kept) in w.history.keptBy state do
    let before := mkApp (mkConst ``MachineState.kernel) earlier
    let limited ← mkEqRefl (mkConst ``Bool.false)
    let misses (listed : Name) := allRegions c listed (mkApp (mkConst ``Misses) span.set) (span.misses? (mkApp (mkConst field) earlier))
    let keeps ← if (← whnfD (mkApp (mkConst ``Changes.kernel) c)) == noRemapping then
        pure (mkApp4 (mkConst ``Changes.KeepsMapping.of_none) span.set c before (← mkEqRefl noRemapping))
      else
        let stays ← match ← misses ``Changes.remapped with
          | .inl stays => pure stays
          | .inr r => stop := stop <|> some (.remaps state r); continue
        let some mapped ← span.mapped? before | stop := stop <|> some (.mayMap state); continue
        pure (mkApp5 (mkConst ``Changes.KeepsMapping.of_mapped) span.set c before mapped stays)
    let call (law : Name) := mkApp7 (mkConst law) span.set state earlier c kept limited keeps
    if kernel then return .ok (before, call ``Unchanged.callAccess)
    match ← misses ``Changes.memory with
    | .inl misses => return .ok (mkApp (mkConst field) earlier, mkApp (call ``Unchanged.call) misses)
    | .inr r => stop := stop <|> some (.changes state r)
  if kernel then
    let walked ← w.walk value
    if walked.expr != value then return .ok (← equal walked.expr (← walked.getProof' value))
  return .error (stop.getD .unknown)

meta partial def Walk.span (w : Walk) (r : Expr) : Span where
  set := mkApp (mkConst ``Region.Contains) r
  misses? _ other := return (← w.apart r other).map (mkApp3 (mkConst ``Misses.of_apart) r other)
  mapped? kernel := w.all? kernel r (mkConst ``Access.mapped)

meta partial def Walk.all? (w : Walk) (kernel r test : Expr) : MetaM (Option Expr) := do
  let known ← w.places
  let kernel ← instantiateMVars kernel
  if let some empty ← Places.fills? known r (mkRawNatLit 0) then
    return some (mkApp4 (mkConst ``Kernel.All.of_empty) kernel r test empty)
  for (proof, type) in known do
    let_expr Kernel.All other region given := type | continue
    unless ← Places.same other kernel do continue
    let some inside ← Places.inside? r region known | continue
    let holds := mkApp6 (mkConst ``Kernel.All.inside) kernel r region given proof inside
    if ← Places.same given test then return some holds
    if let some weaker ← Places.decided? (mkAppN (mkConst ``Kernel.All.weaken) #[kernel, r, given, test, holds]) then
      return some weaker
  if let some (earlier, pointer, size, access) := kernel.app4? ``Kernel.setAccess then
    if let some both ← Places.decided? (mkAppN (mkConst ``Kernel.All.setAccess_both) #[earlier, r, pointer, size, access, test]) then
      if let some holds ← w.all? earlier r test then return some (mkApp both holds)
      for (q, placed) in ← w.placements pointer size do
        let some inside ← Places.insideSlice? known r q | continue
        let some fills ← Places.fills? known q size | continue
        return ← Places.decided? (mkAppN (mkConst ``Kernel.All.setAccess_inside)
          #[earlier, q, r, pointer, size, access, test, placed, fills, inside])
      return none
  let .ok (earlier, same) ← w.step (w.span r) kernel | return none
  return (← w.all? earlier r test).map (mkApp6 (mkConst ``Kernel.All.of_unchanged) earlier kernel r test same)

meta partial def Walk.regionStep (w : Walk) (r memory : Expr) :
    MetaM (Expr × Option Expr × Option (MetaM (MessageData × Bool))) := do
  let why ← match ← w.step (w.span r) memory with
    | .ok (earlier, same) => return (earlier, some same, none)
    | .error why => pure why
  if let some (earlier, base, length, bytes, fact) ← store? w.history memory then
    for (other, placed) in ← w.placements base length do
      let some inside ← Places.insideSlice? (← w.places) r other | continue
      let some fills ← Places.fills? (← w.places) other length | continue
      let written := mkApp7 (mkConst ``Region.Same.storeBytes_fills) other base length placed fills earlier bytes
      let stored := mkApp4 (mkConst ``Memory.storeBytes) earlier base length bytes
      let same := mkApp6 (mkConst ``Region.Same.inside) r other bytes stored written inside
      return (bytes, some (← mkEqMPR (← mkCongrArg (mkApp2 (mkConst ``Region.Same) r bytes) fact) same), none)
  let disjoint (other : Expr) := m!"If the ranges are disjoint, supply `{mkApp2 (mkConst ``Region.Apart) r other}`."
  let ended (state : Expr) : MetaM MessageData := return m!"stopped at the nested block that ended in {← describe state}: the block may"
  return (memory, none, match why with
    | .unknown => none
    | .unplaced store => some (do return (m!"stopped at {← store}which I could not place in a region.", false))
    | .writes store other => some (do
      let hint := if ← overlap r other then m!"The ranges overlap." else disjoint other
      return (m!"stopped at {← store}into `{other}`. {hint}", true))
    | .changes state other => some (do
      let apart := if (← Places.inside? r other).isSome || (← overlap r other) then m!"" else m!" {disjoint other}"
      return (m!"{← ended state} change `{other}`.{apart} \
        If it never writes the bytes you need, narrow its change list to exclude them. \
        Otherwise, state what you need in its postcondition.", false))
    | .remaps state other => some (do return (m!"{← ended state} unmap or protect `{other}`.", false))
    | .mayMap state => some (do return (m!"{← ended state} map memory, and nothing says `{r}` was mapped before it. \
        Prove that it was, for example with `Kernel.Readable`.", false)))

private meta partial def Walk.concreteRead? (w : Walk) (memory address size : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some ⟨64, addrVal⟩ ← getBitVecValue? address | return none
  let some n ← getNatValue? size | return none
  unless n ≤ Internal.xmmBytes do return none
  let finish (bytes : Array Nat) (listExpr sliceProof : Expr) : MetaM (Expr × Expr) := do
    let bvExpr := toExpr (BitVec.ofNat (8 * n) (bytes.foldr (fun b acc => b + 256 * acc) 0))
    return (bvExpr, mkAppN (mkConst ``Internal.readLittleEndian_of_readSlice)
      #[memory, address, size, listExpr, sliceProof, bvExpr, ← mkEqRefl bvExpr])
  if !memory.hasFVar && !memory.hasMVar then
    let some (bytes, listExpr) ← evalBytes? memory addrVal n false | return none
    return some (← finish bytes listExpr (← mkEqRefl listExpr))
  for (m, r?, src, proof) in w.concrete do
    unless m == memory do continue
    match r? with
    | none =>
      let some (bytes, listExpr) ← evalBytes? src addrVal n true | continue
      return some (← finish bytes listExpr (mkApp4 proof address size listExpr (← mkEqRefl (← mkAppM ``Option.some #[listExpr]))))
    | some r =>
      let some placed ← (← w.placements address size).findSomeM? fun (other, p) =>
        return (← Places.inside? other r).map (mkApp6 (mkConst ``Region.Has.inside) other r address size p) | continue
      let some (bytes, listExpr) ← evalBytes? src addrVal n false | continue
      return some (← finish bytes listExpr (← mkEqSymm (mkApp7 (mkConst ``Region.Same.readSlice) r src memory proof address size placed)))
  return none

private meta partial def Walk.region (w : Walk) (r memory : Expr) : MetaM (Expr × Option Expr) :=
  memo w.regions (r, memory) do
    let (earlier, some same, _) ← w.regionStep r memory | return (memory, none)
    let (first, some rest) ← w.region r earlier | return (earlier, some same)
    return (first, some (mkApp6 (mkConst ``Region.Same.trans) r first earlier memory rest same))

meta partial def Walk.walk (w : Walk) (e : Expr) (limit : Nat := w.count) : MetaM Simp.Result := do
  let state := (← w.answers.get)[limit]?.getD {}
  if let some hit := state.cache.find? e then return { hit with expr := ← instantiateMVars hit.expr }
  let procs := ({} : Simp.Simprocs).addCore #[.star] ``openAbbrev false (.inr (openAbbrev w.history.later))
  let procs := procs.addCore #[.star] `rivetLocation false (.inl fun sub => do
    if let some (rhs, proof) := w.history.equations[sub]? then return .visit { expr := rhs, proof? := some proof }
    if (registerFile? sub).isSome then
      if let some (rhs, proof) := w.history.equations[sub.appFn!]? then
        return .visit { expr := rhs.beta #[sub.appArg!], proof? := some (← mkCongrFun proof sub.appArg!) }
    if (registerFile? sub).isSome then return ← unchangedRegister w.history sub
    if sub.isAppOf ``MachineState.code then return ← unchangedCode w.history sub
    if sub.isAppOf ``MachineState.files then return ← unchangedFiles w.history sub
    return ← unchangedKernel w.history sub)
  let procs := procs.addCore #[.star] `rivetValue true (.inl fun sub => do
    unless (location? sub).isSome || sub.isAppOfArity ``FileSystem.unread 2 do return .continue
    if sub.hasLooseBVars then return .continue
    let word := sub.isAppOfArity ``readLittleEndian 3
    if word || sub.isAppOfArity ``readSlice 3 then
      let #[memory, address, size] := sub.getAppArgs | unreachable!
      if moves w.history memory then
        for (r, placed) in ← w.placements address size do
          if let (earlier, some same) ← w.region r memory then
            let eq := mkApp7 (mkConst ``Region.Same.readSlice) r earlier memory same address size placed
            let eq ← if word then
              mkAppM ``Iff.mp #[mkApp5 (mkConst ``Rivet.readSlice_eq_iff_readLittleEndian) earlier memory address address size, eq]
            else pure eq
            return .visit { expr := mkApp3 sub.getAppFn earlier address size, proof? := some (← mkEqSymm eq) }
      if word then
        if let some (width, value, base) := memory.app3? ``littleEndianAt then
          if let some (distance, place) ← Places.between? address base then
            if let some n ← getNatValue? size then
              if distance + n ≤ 2^64 then
                let proof := mkAppN (mkConst ``readLittleEndian_littleEndianAt) #[width, value, base, address, mkNatLit distance,
                  size, place, Places.leProof (mkNatLit (distance + n)) (mkNatLit (2^64))]
                return .visit { expr := (← inferType proof).eq?.get!.2.2, proof? := some proof }
    for (rank, source, lhs, rhs) in w.candidates[bucket sub]?.getD #[] do
      if rank ≥ limit then break
      let mut proof := source
      if lhs.isAppOfArity ``readLittleEndian 3 || lhs.isAppOfArity ``readSlice 3 then
        unless sub.isAppOfArity lhs.getAppFn.constName! 3 do continue
        let memory := lhs.getArg! 0
        let addr := lhs.getArg! 1
        let size := lhs.getArg! 2
        let pointer ← w.walk addr rank
        unless ← Places.same pointer.expr (sub.getArg! 1) do continue
        let length ← w.walk size rank
        unless ← Places.same length.expr (sub.getArg! 2) do continue
        if pointer.proof?.isSome || length.proof?.isSome then
          let eq ← mkCongr (← mkCongrArg (mkApp lhs.getAppFn memory) (← pointer.getProof' addr))
            (← length.getProof' size)
          proof ← mkEqTrans (← mkEqSymm eq) proof
      else if keyedRead lhs then
        unless keyedRead sub do continue
        let key ← w.walk lhs.appArg! rank
        unless ← Places.same key.expr sub.appArg! do continue
        if let some equal := key.proof? then
          proof ← mkEqTrans (← mkEqSymm (← mkCongrArg lhs.appFn! equal)) proof
        if sub.appFn! != lhs.appFn! then
          let memory := sub.getArg! 0
          unless sub.isAppOfArity ``readPath 2 && moves w.history memory do continue
          let asSlice (m : Expr) := mkApp3 (mkConst ``readPath_eq_iff) m sub.appArg! rhs
          let prior := asSlice (lhs.getArg! 0)
          let current := asSlice memory
          let before ← w.walk (← inferType prior).appArg! rank
          let after ← w.walk (← inferType current).appArg! rank
          unless before.expr == after.expr do continue
          let eq ← mkEqTrans (← before.getProof) (← mkEqSymm (← after.getProof))
          proof ← mkAppM ``Iff.mpr #[current, ← mkEqMP eq (← mkAppM ``Iff.mp #[prior, proof])]
      else if keyedRead sub then
        continue
      let right ← w.walk rhs rank
      if (right.expr.find? (· == sub)).isSome then
        w.skipped.modify (·.push (source, sub, m!"its value reads it again"))
        continue
      if let some equal := right.proof? then proof ← mkEqTrans proof equal
      w.used.modify (·.push (source, sub, right.expr))
      return .visit { expr := right.expr, proof? := some proof }
    if sub.isAppOfArity ``FileSystem.unread 2 then
      if let some value ← withTransparency .default <| unfoldDefinition? sub then return .visit { expr := value }
    if word then
      let #[memory, address, size] := sub.getAppArgs | unreachable!
      if let some (value, proof) ← w.concreteRead? memory address size then
        return .visit { expr := value, proof? := some proof }
    return .continue)
  let procs := procs.addCore #[.const ``Kernel.setAccess 4, .star, .star, .star, .star] `rivetKernel true (.inl fun sub => do
    let_expr Kernel.setAccess kernel pointer size access := sub | return .continue
    let test ← Places.equals access
    for (q, placed) in ← w.placements pointer size do
      let some same ← w.all? kernel q test | continue
      return .visit { expr := kernel, proof? := some (← mkAppM ``Kernel.setAccess_same #[placed, same]) }
    return .continue)
  let (result, state) ← simpCore e w.context (w.reductions.push procs) (s := state)
  unless e.hasMVar do w.answers.modify (·.insert limit (caches state))
  return { result with expr := ← instantiateMVars result.expr }

meta partial def Walk.places (w : Walk) : MetaM (Array (Expr × Expr)) := do
  if let some known ← w.placeCache.get then return known
  let written := w.fields.filter fun (_, part) => !(Places.regions part).isEmpty
  let written := written ++ (← Places.ownPlaces (written.flatMap (Places.regions ·.2)))
  let mut known := written.flatMap fun fact => #[fact, fact]
  let mut pending := Array.range written.size
  repeat
    let snapshot := { w with
      placeCache := ← IO.mkRef (some known), answers := ← IO.mkRef {},
      readPlaces := ← IO.mkRef {}, regions := ← IO.mkRef {}, apartness := ← IO.mkRef {} }
    let mut retry := #[]
    let mut progress := false
    for i in pending do
      let (proof, type) := known[2*i+1]!
      let result ← snapshot.walk type
      if result.expr != type then
        known := known.set! (2*i+1) (← mkEqMP (← result.getProof' type) proof, result.expr)
        progress := true
      if (result.expr.find? fun e => (e.app3? ``readLittleEndian).any fun (m, _, _) => moves w.history m).isSome then
        retry := retry.push i
    if !progress || retry.isEmpty then break
    pending := retry
  let mut seen : Std.HashSet Expr := {}
  let mut distinct := #[]
  for (proof, type) in known do
    unless seen.contains type do distinct := distinct.push (proof, type)
    seen := seen.insert type
  w.placeCache.set (some distinct)
  return distinct

end

meta def Walk.fact? (w : Walk) (shown : Expr) : MetaM (Option Expr) := do
  for (source, part) in w.fields do
    let result ← w.walk part
    if ← Places.same result.expr shown then return some (← mkEqMP (← result.getProof' part) source)
  return none

meta def Walk.readBack (w : Walk) (goal : MVarId) (hypotheses : Array FVarId := #[]) (target := true) :
    MetaM (Option MVarId) := do
  let run : Simp.Simproc := fun e => return .done (← w.walk e)
  let procs := #[({} : Simp.Simprocs).addCore #[.star] `rivetWalk false (.inl run)]
  let (result, _) ← simpGoal goal (w.context.setFailIfUnchanged false) procs
    (simplifyTarget := target) (fvarIdsToSimp := hypotheses)
  return result.map (·.2)

meta def Walk.make (goal : MVarId) (except : Array Expr := #[])
    (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]) (prior? : Option Walk := none) : TacticM Walk := goal.withContext do
  let facts := (← getLCtx).getFVarIds
  let whole := except.isEmpty && extra.isEmpty
  if whole then
    if let some w := lastWalk.getState (← getEnv) then
      if w.facts == facts then return w
  let history ← History.read
  -- Steps can reuse the user facts and placements, but answers depend on the current history.
  if let some w := prior? then
    if history.lets == w.history.lets && history.users.isEqv w.history.users (·.fvarId == ·.fvarId) then
      let w := { w with facts, history, answers := ← IO.mkRef {}, used := ← IO.mkRef #[] }
      modifyEnv (lastWalk.setState · (some w))
      return w
  let mut aliases : Std.HashSet FVarId := {}
  let mut lets : SimpTheorems := {}
  for id in history.lets do
    let value ← instantiateMVars (← id.getDecl).value
    if mentions value aliases.contains || (value.find? (location? · |>.isSome)).isSome then
      aliases := aliases.insert id
      lets := lets.addLetDeclToUnfold id
  let all := #[← `(Lean.Parser.Tactic.simpLemma| rivet)] ++ extra
  let saved ← getGoals
  setGoals [goal]
  let { ctx, simprocs, .. } ← try mkSimpContext (← `(tactic| simp only [$all,*])) (eraseLocal := false)
    finally setGoals saved
  let ctx := ctx.setSimpTheorems (ctx.simpTheorems.push lets)
  let mut plain := #[]
  let mut low := #[]
  let mut reads := #[]
  let mut skipped := #[]
  let mut fields := #[]
  let mut loaded := #[]
  let mut concrete := #[]
  for decl in history.users do
    for (source, part) in ← ReadBack.parts decl.toExpr decl.type (also := #[``Region.Has, ``Starts]) do
      if let some (holder, code) := part.app2? ``MachineState.Holds then
        loaded := loaded.push (holder, code, source)
      if let some (r, earlier, later) := part.app3? ``Region.Same then
        if !earlier.hasFVar && !earlier.hasMVar then concrete := concrete.push (later, some r, earlier, source)
        else if !later.hasFVar && !later.hasMVar then
          concrete := concrete.push (earlier, some r, later, mkApp4 (mkConst ``Region.Same.symm) r earlier later source)
      match_expr part with
      | Starts file layout args env stack holder =>
        loaded := loaded.push (holder, mkApp2 (mkConst ``Exe.code) file layout, ← mkAppM ``Starts.holds #[source])
        concrete := concrete.push (mkApp (mkConst ``MachineState.memory) holder, none,
          mkApp2 (mkConst ``Internal.Exe.byte) file layout,
          mkAppN (mkConst ``Internal.Starts.readSlice) #[file, layout, args, env, stack, holder, source])
        continue
      | _ => pure ()
      fields := fields.push (source, part)
      if except.contains decl.toExpr || except.contains source then continue
      let some (_, lhs, rhs) := part.eq? | continue
      let mut lhs ← zetaDeltaFVars lhs history.lets
      while (location? lhs).isNone do
        let some name := lhs.getAppFn.constName? | break
        unless (← isReducible name) && !(← isProjectionFn name) do break
        let some unfolded ← unfoldDefinition? lhs | break
        lhs := unfolded.headBeta
      let some of := location? lhs
        | if (location? rhs).isSome then skipped := skipped.push (source, rhs, m!"a fact is written `location = value`")
          continue
      let state := (of.app1? ``MachineState.memory).getD of
      let register := if lhs.isAppOfArity ``BitVec.setWidth 3 then lhs.getArg! 2 else lhs
      let kept ← history.leaves register
      unless state.isFVar && !(← isStepState state) && !history.stores.contains state.fvarId! && kept.isNone do
        skipped := skipped.push (source, lhs, if state.isFVar then m!"the walk goes back past this state"
          else m!"the walk stops only at a state: the block's start, or a nested block's end")
        continue
      let candidate := (source, lhs, rhs)
      if lhs.isAppOfArity ``readLittleEndian 3 || lhs.isAppOfArity ``readSlice 3 ||
          keyedRead lhs then reads := reads.push candidate
      else if lhs.isAppOfArity ``BitVec.setWidth 3 then low := low.push candidate
      else plain := plain.push candidate
  let mut candidates := {}
  let ordered := plain ++ low ++ reads
  for ((source, lhs, rhs), rank) in ordered.zipIdx do
    let key := bucket lhs
    candidates := candidates.insert key ((candidates[key]?.getD #[]).push (rank, source, lhs, rhs))
  let w := {
    facts, history, context := ctx, reductions := simprocs, candidates, count := ordered.size, fields, loaded, concrete
    answers := ← IO.mkRef {}, readPlaces := ← IO.mkRef {}, placeCache := ← IO.mkRef none
    regions := ← IO.mkRef {}, apartness := ← IO.mkRef {}
    used := ← IO.mkRef #[], skipped := ← IO.mkRef skipped }
  if whole then modifyEnv (lastWalk.setState · (some w))
  return w

meta def Walk.held (w : Walk) (state : Expr) : MetaM (Array (Expr × Expr)) := do
  let code (state : Expr) := mkApp (mkConst ``MachineState.code) state
  let mine ← w.walk (code state)
  w.loaded.filterMapM fun (holder, held, holds) => do
    let theirs ← w.walk (code holder)
    unless theirs.expr == mine.expr do return none
    let same ← mkEqTrans (← mine.getProof) (← mkEqSymm (← theirs.getProof))
    return some (held, mkApp5 (mkConst ``Internal.MachineState.Holds.of_eq) state holder held same holds)

-- Replay without cached answers to collect the facts responsible for this result.
meta def Walk.notes (w : Walk) (asked shown : Expr) : MetaM (Array MessageData) := do
  let fresh := { w with answers := ← IO.mkRef {}, used := ← IO.mkRef #[] }
  discard <| fresh.walk asked
  let mut notes := #[]
  let mut seen : Std.HashSet Expr := {}
  for (source, key, value) in ← fresh.used.get do
    if value.hasFVar && (shown.find? (· == value)).isSome && !seen.contains source then
      seen := seen.insert source
      notes := notes.push m!"\n`{key}` is read as `{value}`, by `{source}`."
  for (_, candidates) in w.candidates do
    if candidates.size < 2 || seen.contains candidates[0]!.2.1 then continue
    let (_, first, lhs, value) := candidates[0]!
    if (shown.find? (· == value)).isNone then continue
    for (_, second, other, alias) in candidates do
      if lhs == other && value != alias && (shown.find? (· == alias)).isSome then
        notes := notes.push m!"\n`{first}` and `{second}` give different expressions for `{lhs}`. \
          The first matching equation wins. Prove `{value} = {alias}` explicitly."
        break
  for (source, location, why) in ← w.skipped.get do
    if [asked, shown].any (·.find? (· == location) |>.isSome) && !seen.contains source then
      seen := seen.insert source
      notes := notes.push m!"\n`{source}` does not say what `{location}` holds: {why}."
  return notes

end ReadBack

end Rivet.Internal
