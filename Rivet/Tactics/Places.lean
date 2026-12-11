module
public import Rivet.Laws.Regions
public import Rivet.Tactics.Registers
public meta import Lean
-- Where bytes are, compared without arithmetic on the hypotheses. A region starts at a pointer: a root
-- where it was made, a region `r.at q n` at `q`. Two pointers that are one expression plus or minus literals
-- are a literal number of bytes apart, and so are two regions that start at them. Two ranges are asked one
-- thing: is one inside the other, or are they apart? A pointer is placed by a hypothesis `r.Has q n`, or a
-- region where it starts. What the kernel allows a region is a hypothesis, or an access it set; two regions are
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

meta def at? := view? ``Region.at 4

meta def root? := view? ``Region.root 3

-- A region's length as its constructor was given it, and the certificate for that length.
meta def length? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some args ← at? r then return some (args[2]!, mkAppN (mkConst ``Region.at_length) args)
  return (← root? r).map fun args => (args[1]!, mkAppN (mkConst ``Region.root_length) args)

-- The pointer a region starts at, by its constructor, and the certificate `r.base = pointer.toNat`.
meta def start? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some args ← at? r then return some (args[1]!, mkAppN (mkConst ``Region.at_base) args)
  return (← root? r).map fun args => (args[0]!, mkAppN (mkConst ``Region.root_base) args)

-- Compare two regions that start one expression plus literals apart, applying the law to their offsets
-- and lengths.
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

-- `a`'s bytes lie in `b`: a region at a pointer in `b`, or two regions compared by where they start.
meta partial def inside? (a b : Expr) : MetaM (Option Expr) := do
  if ← same a b then return some (mkApp (mkConst ``Region.Inside.refl) a)
  if let some args ← at? a then
    let parent := args[0]!
    let within := mkAppN (mkConst ``Region.Inside.at) args
    if ← same parent b then return some within
    if let some rest ← inside? parent b then
      return some (mkApp5 (mkConst ``Region.Inside.trans) a parent b within rest)
  compareRanges a b ``Region.Inside.of_start fun i n j m =>
    let distance := (i + (2^64 - j)) % 2^64
    distance + n ≤ m && distance < m

-- A region is placed where it starts: the place of each region and of the regions it is in.
meta def ownPlaces (regions : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut found : Array (Expr × Expr) := #[]
  for r in regions do
    let mut region := r
    repeat
      let (proof, pointer, length, parent) ← if let some args ← at? region then
          pure (mkAppN (mkConst ``Region.at_has) args, args[1]!, args[2]!, some args[0]!)
        else if let some args ← root? region then
          pure (mkAppN (mkConst ``Region.root_has) args, args[0]!, args[1]!, none)
        else break
      let place := mkApp3 (mkConst ``Region.Has) region pointer length
      unless found.any (·.2 == place) do found := found.push (proof, place)
      let some next := parent | break
      region := next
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
-- size, or one that covers it, the pointer a literal number of bytes past its own, which puts the access
-- in exactly those bytes of `r`, `r.at pointer size`.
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
    let cover := mkAppN (mkConst ``Region.Has.cover) #[candidate, at_, pointer, length, size, mkRawNatLit distance,
      proof, place, leProof (mkRawNatLit (distance + bytes)) length, leProof (mkRawNatLit 1) size]
    let args := #[candidate, pointer, size, cover]
    found := found.push (mkAppN (mkConst ``Region.at) args, mkAppN (mkConst ``Region.at_has) args)
  return found

-- `r.Has pointer size`: a place of the access in bytes inside `r`.
meta def has? (known : Array (Expr × Expr)) (r pointer size : Expr) : MetaM (Option Expr) := do
  let r ← instantiateMVars r
  for (region, proof) in ← places (known ++ (← ownPlaces #[r])) pointer size do
    if let some inside ← inside? region r then
      return some (mkApp6 (mkConst ``Region.Has.inside) region r pointer size proof inside)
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

-- `r.Apart other`: two regions that start one expression plus literals apart and do not meet, by their numbers; a hypothesis, either way
-- round, about regions the two lie in; or a `Free` hypothesis whose kernel holds the other mapped, both nonempty.
-- `visiting` are the pairs asked already on the way here.
meta partial def apart? (known : Array (Expr × Expr)) (r other : Expr) (visiting : List (Expr × Expr) := []) :
    MetaM (Option Expr) := do
  let test i n j m := let distance := (j + (2^64 - i)) % 2^64; n ≤ distance && distance + m ≤ 2^64
  if let some proof ← compareRanges r other ``Region.Apart.of_start test then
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
