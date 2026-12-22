module
public import Rivet.Laws.Regions
public import Rivet.Tactics.Registers
-- Compare addresses by their literal offsets from a common base. Symbolic bounds need an explicit placement.
public section
namespace Rivet.Internal
open Lean Meta

namespace Places

meta def same (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth <| withReducible <| isDefEq a b

meta def leProof (a b : Expr) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b reflBoolTrue

-- Return the base, byte offset, and a proof that their sum is the pointer.
meta partial def offset (pointer : Expr) : MetaM (Expr × Nat × Expr) := do
  let pointer ← instantiateMVars pointer
  if let some ⟨width, value⟩ ← getBitVecValue? pointer then
    if width == 64 then return (toExpr 0#64, value.toNat, mkApp (mkConst ``Offset.literal) pointer)
  let folded (inner literal : Expr) (law : Name) (sum : Nat → Nat → Nat) :
      MetaM (Option (Expr × Nat × Expr)) := do
    let some ⟨width, value⟩ ← getBitVecValue? literal | return none
    unless width == 64 do return none
    let (base, bytes, proof) ← offset inner
    let total := sum bytes value.toNat % 2^64
    return some (base, total, mkApp5 (mkConst law) inner base (mkRawNatLit bytes) proof literal)
  let found ← match_expr pointer with
    | HAdd.hAdd _ _ _ _ base literal => folded base literal ``Offset.add (· + ·)
    | HSub.hSub _ _ _ _ base literal => folded base literal ``Offset.sub (fun bytes value => bytes + (2^64 - value))
    | _ => pure none
  if let some found := found then return found
  if let some name := pointer.getAppFn.constName? then
    if (← isReducible name) && !(← isProjectionFn name) then
      if let some unfolded ← unfoldDefinition? pointer then
        return ← offset unfolded.headBeta
  return (pointer, 0, mkApp (mkConst ``Offset.refl) pointer)

-- The distance is unsigned, so a pointer eight bytes earlier has distance 2^64 − 8.
meta def between? (pointer other : Expr) : MetaM (Option (Nat × Expr)) := do
  let (base, bytes, placed) ← offset pointer
  if ← same base other then return some (bytes, placed)
  let (otherBase, otherBytes, otherPlaced) ← offset other
  unless ← same base otherBase do return none
  let distance := (bytes + (2^64 - otherBytes)) % 2^64
  let proof := mkAppN (mkConst ``Offset.between) #[pointer, other, base, mkRawNatLit bytes, mkRawNatLit otherBytes,
    placed, otherPlaced, mkRawNatLit distance, ← mkEqRefl (mkRawNatLit bytes)]
  return some (distance, proof)

meta def regions (type : Expr) : Array Expr :=
  match_expr type with
  | Region.Has r _ _ => #[r]
  | Region.Apart r other => #[r, other]
  | Region.Same r _ _ => #[r]
  | Kernel.All _ r _ => #[r]
  | Eq _ length _ => if length.isAppOfArity ``Region.length 1 then #[length.appArg!] else #[]
  | _ => #[]

private meta def view? (ctor : Name) (arity : Nat) (region : Expr) : MetaM (Option (Array Expr)) := do
  let r ← whnfR (← instantiateMVars region)
  return if r.isAppOfArity ctor arity then some r.getAppArgs else none

meta def at? := view? ``Region.at 4

meta def root? := view? ``Region.root 3

meta def length? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some args ← at? r then return some (args[2]!, mkAppN (mkConst ``Region.length_at) args)
  return (← root? r).map fun args => (args[1]!, mkAppN (mkConst ``Region.root_length) args)

meta def start? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some args ← at? r then return some (args[1]!, mkAppN (mkConst ``Region.base_at) args)
  return (← root? r).map fun args => (args[0]!, mkAppN (mkConst ``Region.root_base) args)

private meta def compareRanges (a b : Expr) (law : Name) (test : Nat → Nat → Nat → Nat → Bool) :
    MetaM (Option Expr) := do
  let (some (pointerA, baseA), some (pointerB, baseB)) := (← start? a, ← start? b) | return none
  let (startA, i, placedA) ← offset pointerA
  let (startB, j, placedB) ← offset pointerB
  unless ← same startA startB do return none
  let (some (n, lengthA), some (m, lengthB)) := (← length? a, ← length? b) | return none
  let (some n, some m) := (← getNatValue? n, ← getNatValue? m) | return none
  unless test i n j m do return none
  return some (mkAppN (mkConst law) #[a, b, pointerA, pointerB, startA, mkRawNatLit i, mkRawNatLit j,
    mkRawNatLit n, mkRawNatLit m, baseA, placedA, baseB, placedB, lengthA, lengthB, reflBoolTrue])

private meta def enclosures (known : Array (Expr × Expr)) (r : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut found := #[(r, mkApp (mkConst ``Region.Inside.refl) r)]
  let mut i := 0
  while i < found.size do
    let (slice, sub) := found[i]!
    i := i + 1
    let some args ← at? slice | continue
    let mut parents := #[(args[0]!, args[3]!)]
    for (proof, type) in known do
      let_expr Region.Has outer p n := type | continue
      if p == args[1]! && n == args[2]! then parents := parents.push (outer, proof)
    for (outer, proof) in parents do
      if found.any (·.1 == outer) then continue
      let inside := mkApp2 (mkAppN (mkConst ``Region.Inside.at) args) outer proof
      found := found.push (outer, mkApp5 (mkConst ``Region.Inside.trans) r slice outer sub inside)
  return found

private meta def insideFrom? (a b : Expr) (options : Array (Expr × Expr)) : MetaM (Option Expr) := do
  let test i n j m :=
    let distance := (i + (2^64 - j)) % 2^64
    distance + n ≤ m && distance < m
  for (outer, sub) in options do
    if ← same outer b then return some sub
    if let some within ← compareRanges outer b ``Region.Inside.of_start test then
      return some (mkApp5 (mkConst ``Region.Inside.trans) a outer b sub within)
  return none

meta def inside? (a b : Expr) (known : Array (Expr × Expr) := #[]) : MetaM (Option Expr) := do
  if ← same a b then return some (mkApp (mkConst ``Region.Inside.refl) a)
  insideFrom? a b (← enclosures known a)

meta def ownPlaces (regions : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut found : Array (Expr × Expr) := #[]
  for r in regions do
    let mut region := r
    repeat
      let (proof, pointer, length, parent) ← if let some args ← at? region then
          pure (mkAppN (mkConst ``Region.has_at) args, args[1]!, args[2]!, some args[0]!)
        else if let some args ← root? region then
          pure (mkAppN (mkConst ``Region.root_has) args, args[0]!, args[1]!, none)
        else break
      let place := mkApp3 (mkConst ``Region.Has) region pointer length
      unless found.any (·.2 == place) do found := found.push (proof, place)
      let some next := parent | break
      region := next
  return found

meta def fills? (known : Array (Expr × Expr)) (r size : Expr) : MetaM (Option Expr) := do
  let whole := mkApp (mkConst ``Region.length) r
  if ← same whole size then return some (mkApp (mkConst ``Nat.le_refl) whole)
  if let some (written, law) ← length? r then
    if ← same written size then return some (mkApp3 (mkConst ``Nat.le_of_eq) whole size law)
  for (proof, type) in known do
    let some (_, length, given) := type.eq? | continue
    if (← same length whole) && (← same given size) then
      return some (mkApp3 (mkConst ``Nat.le_of_eq) whole size proof)
  return none

meta def places (known : Array (Expr × Expr)) (pointer size : Expr) : MetaM (Array (Expr × Expr)) := do
  let pointer ← instantiateMVars pointer
  let size ← instantiateMVars size
  let bytes? ← getNatValue? size
  let mut found := #[]
  for (proof, type) in known do
    let_expr Region.Has candidate at_ length := type | continue
    let here ← same at_ pointer
    let cover ← if here && (← same length size) then do
      pure proof
    else if here && size.isAppOfArity ``Min.min 4 then do
      let_expr Min.min _ _ a b := size | unreachable!
      let le ← if ← same length a then pure ``Nat.min_le_left
        else if ← same length b then pure ``Nat.min_le_right
        else continue
      let start ← mkAppM ``BitVec.toNat #[pointer]
      let finish ← mkAppM ``Nat.add_le_add_left #[mkApp2 (mkConst le) a b, start]
      mkAppM ``Region.Has.subrange #[proof, mkApp (mkConst ``Nat.le_refl) start, finish]
    else do
      let some bytes := bytes? | continue
      let some room := (← getNatValue? length) <|> (← getNatValue? (← whnfR length)) | continue
      let some (distance, place) ← between? pointer at_ | continue
      unless distance + bytes ≤ room && distance < room do continue
      pure <| mkAppN (mkConst ``Region.Has.cover) #[candidate, at_, pointer, length, size, mkRawNatLit distance,
        proof, place, leProof (mkRawNatLit (distance + bytes)) length, leProof (mkRawNatLit (distance + 1)) length]
    let args := #[candidate, pointer, size, cover]
    found := found.push (mkAppN (mkConst ``Region.at) args, mkAppN (mkConst ``Region.has_at) args)
  return found

meta def insideSlice? (known : Array (Expr × Expr)) (r slice : Expr) : MetaM (Option Expr) := do
  if let some proof ← inside? r slice known then return some proof
  let_expr Region.at parent pointer size placed := slice | return none
  let some sub ← inside? r parent known | return none
  let some fills ← fills? known parent size | return none
  return some (mkApp7 (mkConst ``Region.Inside.at_of_full_length) r parent pointer size placed fills sub)

meta def has? (known : Array (Expr × Expr)) (r pointer size : Expr) : MetaM (Option Expr) := do
  let r ← instantiateMVars r
  for (region, proof) in ← places (known ++ (← ownPlaces #[r])) pointer size do
    if let some inside ← inside? region r known then
      return some (mkApp6 (mkConst ``Region.Has.inside) region r pointer size proof inside)
  return none

-- Supply a law’s final Boolean premise only when it holds by reduction.
meta def decided? (law : Expr) : MetaM (Option Expr) := do
  let .forallE _ domain _ _ ← whnf (← inferType law) | return none
  let some (_, value, wanted) := domain.eq? | return none
  unless (← whnfD value) == wanted do return none
  return some (mkApp law (← mkEqRefl wanted))

meta def equals (access : Expr) : MetaM Expr :=
  withLocalDeclD `a (mkConst ``Access) fun a => do mkLambdaFVars #[a] (← mkAppM ``BEq.beq #[a, access])

meta def apart? (known : Array (Expr × Expr)) (r other : Expr) : MetaM (Option Expr) := do
  let test i n j m :=
    let distance := (j + (2^64 - i)) % 2^64
    n ≤ distance && distance + m ≤ 2^64
  if let some proof ← compareRanges r other ``Region.Apart.of_start test then
    return some proof
  let left ← enclosures known r
  let right ← enclosures known other
  for (proof, type) in known do
    let_expr Region.Apart first second := type | continue
    for (a, b, flip) in [(first, second, false), (second, first, true)] do
      let some firstInside ← insideFrom? r a left | continue
      let some secondInside ← insideFrom? other b right | continue
      let apart := if flip then mkApp3 (mkConst ``Region.Apart.symm) first second proof else proof
      return some (mkApp7 (mkConst ``Region.Apart.inside) r other a b apart firstInside secondInside)
  for (a, b, flip) in [(r, other, false), (other, r, true)] do
    if let some proof ← fills? known a (mkRawNatLit 0) then
      let apart := mkApp3 (mkConst ``Region.Apart.of_empty) a b proof
      return some (if flip then mkApp3 (mkConst ``Region.Apart.symm) a b apart else apart)
  for (x, first) in left do
    for (y, second) in right do
      if x == r && y == other then continue
      if let some apart ← compareRanges x y ``Region.Apart.of_start test then
        return some (mkApp7 (mkConst ``Region.Apart.inside) r other x y apart first second)
  return none

-- Follow permission updates backwards until one covers the region or a hypothesis implies the test.
-- `before` continues from the start of a nested block that changed the kernel.
meta partial def all? (known : Array (Expr × Expr)) (before : Expr → MetaM (Option Expr))
    (kernel r test : Expr) : MetaM (Option Expr) := do
  let kernel ← instantiateMVars kernel
  if let some empty ← fills? known r (mkRawNatLit 0) then
    return some (mkApp4 (mkConst ``Kernel.All.of_empty) kernel r test empty)
  for (proof, type) in known do
    let_expr Kernel.All other region given := type | continue
    unless ← same other kernel do continue
    let some inside ← inside? r region known | continue
    let holds := mkApp6 (mkConst ``Kernel.All.inside) kernel r region given proof inside
    if ← same given test then return some holds
    if let some weaker ← decided? (mkAppN (mkConst ``Kernel.All.weaken) #[kernel, r, given, test, holds]) then
      return some weaker
  if let some (earlier, target) := kernel.app2? ``Kernel.setBreak then
    return (← all? known before earlier r test).map
      (mkAppN (mkConst ``Kernel.All.setBreak) #[earlier, r, test, target, ·])
  let_expr Kernel.setAccess earlier pointer size access := kernel | before kernel
  if let some both ← decided? (mkAppN (mkConst ``Kernel.All.setAccess_both) #[earlier, r, pointer, size, access, test]) then
    if let some holds ← all? known before earlier r test then
      return some (mkApp both holds)
    for (q, placed) in ← places known pointer size do
      let some inside ← insideSlice? known r q | continue
      let some fills ← fills? known q size | continue
      return ← decided? (mkAppN (mkConst ``Kernel.All.setAccess_inside)
        #[earlier, q, r, pointer, size, access, test, placed, fills, inside])
    return none
  for (q, placed) in ← places known pointer size do
    if (← inside? r q).isSome then return none
    let some apart ← apart? known r q | continue
    let some holds ← all? known before earlier r test | continue
    return some (mkAppN (mkConst ``Kernel.All.setAccess_apart) #[earlier, q, r, pointer, size, access, test, placed, apart, holds])
  return none

meta def nearby (known : Array (Expr × Expr)) (pointer : Expr) : MetaM MessageData := do
  let mut nearby := #[]
  for (_, type) in known do
    let_expr Region.Has _ p _ := type | continue
    if ← same pointer p then nearby := nearby.push type
    if nearby.size == 3 then break
  unless nearby.isEmpty do
    return m!"Placements at this pointer include {MessageData.joinSep (nearby.toList.map fun h => m!"`{h}`") ", "}."
  let mut found : Array Expr := #[]
  for r in known.flatMap (regions ·.2) do
    unless ← found.anyM (same · r) do found := found.push r
    if found.size == 3 then break
  if found.isEmpty then return m!"I found no named region."
  return m!"Regions in scope include {MessageData.joinSep (found.toList.map fun r => m!"`{r}`") ", "}."

end Places

end Rivet.Internal
