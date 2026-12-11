module
public import Rivet.Laws.Regions
public import Rivet.Tactics.Registers
public meta import Lean
-- Where bytes are, compared without arithmetic on the hypotheses. Bytes are a range of a region: a region
-- cut from a root through parts at literal offsets is that many bytes into it. Two ranges are asked one
-- thing: is one inside the other, or are they apart? A pointer is placed by a hypothesis `r.Has q n`, or a
-- root where it starts; two pointers that are one expression plus or minus literals are a literal number
-- of bytes apart. What the kernel allows a region is a hypothesis, or an access it set; two regions are
-- apart by a hypothesis, or when the kernel holds one free and the other mapped.
public section
namespace Rivet.Internal
open Lean Meta

namespace Places

-- The same as written, through `abbrev`s.
meta def same (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth <| withReducible <| isDefEq a b

-- A comparison whose two natural numbers have already been compared.
meta def leProof (a b : Expr) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b reflBoolTrue

-- A pointer as an expression plus a literal: the expression, the literal, and the proof of
-- `pointer = base + BitVec.ofNat 64 offset`. Literals added and subtracted fold; a literal pointer is
-- off `0#64`; any other pointer is itself plus zero. Its certificate composes the equations for the summands.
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
  -- Through an `abbrev`: `frameBase a` may be `a.stackPointer - 16624#64`.
  if let some name := pointer.getAppFn.constName? then
    if (← isReducible name) && !(← isProjectionFn name) then
      if let some unfolded ← unfoldDefinition? pointer then
        return ← offset unfolded.headBeta
  return (pointer, 0, mkApp (mkConst ``Offset.refl) pointer)

-- How many bytes `pointer` is past `other`, as words, when both are off one expression: the number,
-- and the equation `pointer = other + BitVec.ofNat 64 distance`.
meta def between? (pointer other : Expr) : MetaM (Option (Nat × Expr)) := do
  let (base, bytes, placed) ← offset pointer
  if ← same base other then return some (bytes, placed)
  let (otherBase, otherBytes, otherPlaced) ← offset other
  unless ← same base otherBase do return none
  let distance := (bytes + (2^64 - otherBytes)) % 2^64
  let proof := mkAppN (mkConst ``Offset.between) #[pointer, other, base, mkRawNatLit bytes, mkRawNatLit otherBytes,
    placed, otherPlaced, mkRawNatLit distance, ← mkEqRefl (mkRawNatLit bytes)]
  return some (distance, proof)

-- The regions a statement names.
meta def regions (type : Expr) : Array Expr :=
  match_expr type with
  | Region.Has r _ _ => #[r]
  | Region.Apart r other => #[r, other]
  | Region.Same r _ _ => #[r]
  | Kernel.All _ r _ => #[r]
  | Eq _ length _ => if length.isAppOfArity ``Region.length 1 then #[length.appArg!] else #[]
  | _ => #[]

-- Recover the constructor arguments as written, following only abbreviations.
private meta def view? (ctor : Name) (arity : Nat) (region : Expr) : MetaM (Option (Array Expr)) := do
  let r ← whnfR (← instantiateMVars region)
  return if r.isAppOfArity ctor arity then some r.getAppArgs else none

meta def part? (r : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  return (← view? ``Region.part 4 r).map fun args => (args[0]!, args[1]!, args[2]!, args[3]!)

meta def root? := view? ``Region.root 3

-- A region's length as its constructor was given it, and the certificate for that length.
meta def length? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some args ← view? ``Region.part 4 r then
    return some (args[2]!, mkAppN (mkConst ``Region.part_length) args)
  return (← root? r).map fun args => (args[1]!, mkAppN (mkConst ``Region.root_length) args)

-- Where a region's bytes are: its base and literal offset through parts (and from 0 for a literal root),
-- with the proof of `r.At base offset`.
meta partial def stem (r : Expr) : MetaM (Expr × Nat × Expr) := do
  if let some (parent, offset, length, inside) ← part? r then
    if let some bytes ← getNatValue? offset then
      let (base, before, at_) ← stem parent
      let proof := mkApp7 (mkConst ``Region.At.part) parent base (mkRawNatLit before) at_ offset length inside
      return (base, before + bytes, proof)
  if let some args ← root? r then
    if let some ⟨64, start⟩ ← getBitVecValue? args[0]! then
      let proof ← mkEqTrans (mkAppN (mkConst ``Region.root_base) args)
        (← mkEqSymm (mkApp (mkConst ``Nat.zero_add) (mkRawNatLit start.toNat)))
      return (mkRawNatLit 0, start.toNat, proof)
  return (mkApp (mkConst ``Region.base) r, 0, mkApp (mkConst ``Region.At.refl) r)

-- Compare the two ranges off their common base, applying the law to their coordinates and lengths.
private meta def compareRanges (a b : Expr) (law : Name) (test : Nat → Nat → Nat → Nat → Bool) :
    MetaM (Option Expr) := do
  let (baseA, i, atA) ← stem a
  let (baseB, j, atB) ← stem b
  unless ← same baseA baseB do return none
  let (some (n, lengthA), some (m, lengthB)) := (← length? a, ← length? b) | return none
  let (some n, some m) := (← getNatValue? n, ← getNatValue? m) | return none
  unless test i n j m do return none
  return some (mkAppN (mkConst law) #[a, b, baseA, mkRawNatLit i, mkRawNatLit j, mkRawNatLit n, mkRawNatLit m,
    atA, atB, lengthA, lengthB, reflBoolTrue])

-- `a`'s bytes lie in `b`: two ranges off one base, by their numbers, or a part of a region inside `b`.
meta partial def inside? (a b : Expr) : MetaM (Option Expr) := do
  if ← same a b then return some (mkApp (mkConst ``Region.Inside.refl) a)
  if let some (parent, offset, length, inside) ← part? a then
    let part := mkApp4 (mkConst ``Region.Inside.part) parent offset length inside
    if ← same parent b then return some part
    if let some rest ← inside? parent b then
      return some (mkApp5 (mkConst ``Region.Inside.trans) a parent b part rest)
  compareRanges a b ``Region.Inside.of_at (fun i n j m => j ≤ i && i + n ≤ j + m)

-- A root is placed where it starts: the place for the root of each region.
meta def rootPlaces (regions : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut roots : Std.HashSet Expr := {}
  let mut found := #[]
  for r in regions do
    let mut root := r
    while let some (parent, _, _, _) ← part? root do root := parent
    let some args ← root? root | continue
    let key := mkAppN (mkConst ``Region.root) (args.extract 0 2)
    if roots.contains key then continue
    roots := roots.insert key
    let place := mkApp3 (mkConst ``Region.Has) root args[0]! args[1]!
    found := found.push (mkAppN (mkConst ``Region.root_has) args, place)
  return found

-- `r.length ≤ size`: `size` bytes fill the region, by the length its constructor was given or a
-- hypothesis `r.length = size`.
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

-- Each place that has the access, in scope order, with its region: a place `r.Has q m` with that pointer and
-- size, or one that covers it, the pointer a literal number of bytes past its own. A place that fills its
-- region puts the access in exactly those bytes of it, a part.
meta def places (known : Array (Expr × Expr)) (pointer size : Expr) : MetaM (Array (Expr × Expr)) := do
  let pointer ← instantiateMVars pointer
  let size ← instantiateMVars size
  let bytes? ← getNatValue? size
  let mut found := #[]
  for (proof, type) in known do
    let_expr Region.Has candidate at_ length := type | continue
    if (← same at_ pointer) && (← same length size) then found := found.push (candidate, proof); continue
    let some bytes := bytes? | continue
    if bytes == 0 then continue
    let some room := (← getNatValue? length) <|> (← getNatValue? (← whnfR length)) | continue
    let some (distance, place) ← between? pointer at_ | continue
    unless distance + bytes ≤ room do continue
    let delta := mkRawNatLit distance
    let positive := leProof (mkRawNatLit 1) size
    let bounds := leProof (mkRawNatLit (distance + bytes)) length
    if let some filled ← fills? known candidate length then
      let limit := mkApp4 (mkConst ``Region.Has.size_le) candidate at_ length proof
      let inside := mkApp5 (mkConst ``Nat.le_trans) (mkRawNatLit (distance + bytes)) length
        (mkApp (mkConst ``Region.length) candidate) bounds limit
      let part := mkApp4 (mkConst ``Region.part) candidate delta size inside
      let exact := mkAppN (mkConst ``Region.Has.exact)
        #[candidate, at_, pointer, length, delta, size, proof, filled, place, inside, positive]
      found := found.push (part, exact)
    else
      let cover := mkAppN (mkConst ``Region.Has.cover)
        #[candidate, at_, pointer, length, size, delta, proof, place, bounds, positive]
      found := found.push (candidate, cover)
  return found

-- `r.Has pointer size`: a place of the access in bytes inside `r`; or, for a part of a region at any offset,
-- its offset past a place that fills the region.
meta def has? (known : Array (Expr × Expr)) (r pointer size : Expr) : MetaM (Option Expr) := do
  let r ← instantiateMVars r
  let known := known ++ (← rootPlaces #[r])
  for (region, proof) in ← places known pointer size do
    if let some inside ← inside? region r then
      return some (mkApp6 (mkConst ``Region.Has.inside) region r pointer size proof inside)
  let some (parent, offset, length, inside) ← part? r | return none
  unless (← getNatValue? length).any (0 < ·) && (← same length size) do return none
  let positive := leProof (mkRawNatLit 1) length
  for (proof, type) in known ++ (← rootPlaces #[parent]) do
    let_expr Region.Has candidate base filled := type | continue
    unless ← same candidate parent do continue
    let some fills ← fills? known parent filled | continue
    let place := mkAppN (mkConst ``Region.Has.part_at) #[parent, base, filled, proof, fills, offset, length, inside, positive]
    let_expr Region.Has _ placed _ := ← inferType place | continue
    if placed == pointer then return some place
  return none

-- A law applied up to a `Bool` it asks be `true` or `false`: that `Bool` evaluated, when it is closed.
meta def decided? (law : Expr) : MetaM (Option Expr) := do
  let .forallE _ domain _ _ ← whnf (← inferType law) | return none
  let some (_, value, wanted) := domain.eq? | return none
  unless (← whnfD value) == wanted do return none
  return some (mkApp law (← mkEqRefl wanted))

-- `(· == access)`.
meta def equals (access : Expr) : MetaM Expr :=
  withLocalDeclD `a (mkConst ``Access) fun a => do mkLambdaFVars #[a] (← mkAppM ``BEq.beq #[a, access])

-- `0 < r.length`: a literal length, or a place of a literal number of bytes.
meta def nonempty? (known : Array (Expr × Expr)) (r : Expr) : MetaM (Option Expr) := do
  let positive := leProof (mkRawNatLit 1)
  if let some (length, law) ← length? r then
    if (← getNatValue? length).any (0 < ·) then
      let whole := mkApp (mkConst ``Region.length) r
      return some (mkApp5 (mkConst ``Nat.lt_of_lt_of_eq) (mkRawNatLit 0) length whole (positive length) (← mkEqSymm law))
  for (proof, type) in known do
    let_expr Region.Has region pointer size := type | continue
    unless (← getNatValue? size).any (0 < ·) && (← same region r) do continue
    return some (mkApp5 (mkConst ``Region.Has.nonempty) r pointer size proof (positive size))
  return none

mutual

-- `r.Apart other`: two ranges of one region that do not meet, by their numbers; a hypothesis, either way
-- round, about regions the two lie in; or a `Free` hypothesis whose kernel holds the other mapped, both nonempty.
-- `visiting` are the pairs asked already on the way here.
meta partial def apart? (known : Array (Expr × Expr)) (r other : Expr) (visiting : List (Expr × Expr) := []) :
    MetaM (Option Expr) := do
  if let some proof ← compareRanges r other ``Region.Apart.of_at (fun i n j m => i + n ≤ j || j + m ≤ i) then
    return some proof
  for (proof, type) in known do
    let_expr Region.Apart first second := type | continue
    for (a, b, flip) in [(first, second, false), (second, first, true)] do
      let some left ← inside? r a | continue
      let some right ← inside? other b | continue
      let apart := if flip then mkApp3 (mkConst ``Region.Apart.symm) first second proof else proof
      return some (mkApp7 (mkConst ``Region.Apart.inside) r other a b apart left right)
  if visiting.any fun (a, b) => (a == r && b == other) || (a == other && b == r) then return none
  let visiting := (r, other) :: visiting
  let free ← equals (mkConst ``Access.unmapped)
  let mapped := mkConst ``Access.mapped
  for (proof, type) in known do
    let_expr Kernel.All kernel region given := type | continue
    for (a, b, flip) in [(r, other, false), (other, r, true)] do
      let some inside ← inside? a region | continue
      let holds := mkApp6 (mkConst ``Kernel.All.inside) kernel a region given proof inside
      let empty? ← if ← same given free then pure (some holds)
        else decided? (mkAppN (mkConst ``Kernel.All.weaken) #[kernel, a, given, free, holds])
      let some empty := empty? | continue
      let some mappedHolds ← all? known kernel b mapped visiting | continue
      let (some first, some second) := (← nonempty? known a, ← nonempty? known b) | continue
      let some law ← decided? (mkAppN (mkConst ``Region.Apart.of_free) #[kernel, a, b, mapped, empty, mappedHolds])
        | continue
      let apart := mkApp2 law first second
      return some (if flip then mkApp3 (mkConst ``Region.Apart.symm) a b apart else apart)
  return none

-- `kernel.All r test`: a hypothesis about a region `r` lies in, with a test that implies this one; or past
-- `setBreak`, which keeps every access; or past `setAccess`, when the access itself passes the test and
-- `earlier` does, or on a region `r` lies in or is apart from.
meta partial def all? (known : Array (Expr × Expr)) (kernel r test : Expr) (visiting : List (Expr × Expr) := []) :
    MetaM (Option Expr) := do
  let kernel ← instantiateMVars kernel
  for (proof, type) in known do
    let_expr Kernel.All other region given := type | continue
    unless ← same other kernel do continue
    let some inside ← inside? r region | continue
    let holds := mkApp6 (mkConst ``Kernel.All.inside) kernel r region given proof inside
    if ← same given test then return some holds
    if let some weaker ← decided? (mkAppN (mkConst ``Kernel.All.weaken) #[kernel, r, given, test, holds]) then
      return some weaker
  if let some (earlier, target) := kernel.app2? ``Kernel.setBreak then
    return (← all? known earlier r test visiting).map
      (mkAppN (mkConst ``Kernel.All.setBreak) #[earlier, r, test, target, ·])
  let_expr Kernel.setAccess earlier pointer size access := kernel | return none
  if let some both ← decided? (mkAppN (mkConst ``Kernel.All.setAccess_both) #[earlier, r, pointer, size, access, test]) then
    if let some holds ← all? known earlier r test visiting then
      return some (mkApp both holds)
    for (q, placed) in ← places known pointer size do
      let some inside ← inside? r q | continue
      let some fills ← fills? known q size | continue
      return ← decided? (mkAppN (mkConst ``Kernel.All.setAccess_inside)
        #[earlier, q, r, pointer, size, access, test, placed, fills, inside])
    return none
  for (q, placed) in ← places known pointer size do
    if (← inside? r q).isSome then return none
    let some apart ← apart? known r q visiting | continue
    let some holds ← all? known earlier r test visiting | continue
    return some (mkAppN (mkConst ``Kernel.All.setAccess_apart) #[earlier, q, r, pointer, size, access, test, placed, apart, holds])
  return none

end

-- For an error only: the regions named in scope, by a place, a permission or apartness.
meta def named (known : Array (Expr × Expr)) : MetaM MessageData := do
  let mut found : Array Expr := #[]
  for r in known.flatMap (regions ·.2) do
    unless ← found.anyM (same · r) do found := found.push r
  if found.isEmpty then return m!"No region is named in scope."
  return m!"The regions named in scope: {MessageData.joinSep (found.toList.map fun r => m!"`{r}`") ", "}."

end Places

end Rivet.Internal
