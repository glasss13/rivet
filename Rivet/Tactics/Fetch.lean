module
public import Rivet.Tactics.CodePage
public meta import Rivet.Tactics.CodePage
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Simp
public section
namespace Rivet.Internal
open Lean Meta Elab Tactic

namespace Fetch

meta def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

meta def addressValue? (address : Expr) : MetaM (Option Nat) := do
  let address ← instantiateMVars address
  if let some ⟨_, value⟩ ← getBitVecValue? address then return some value.toNat
  if address.hasFVar || address.hasMVar then return none
  try
    let value ← withTransparency .default <| whnf (← mkAppM ``BitVec.toNat #[address])
    (evalNat value).run
  catch _ => return none

meta section
deriving instance ToExpr for Reg
deriving instance ToExpr for Reg8
deriving instance ToExpr for Reg16
deriving instance ToExpr for Reg32
deriving instance ToExpr for Width
deriving instance ToExpr for Scale
deriving instance ToExpr for Address
deriving instance ToExpr for Operand
deriving instance ToExpr for Condition
deriving instance ToExpr for BinaryOp
deriving instance ToExpr for ShiftOp
deriving instance ToExpr for RotateOp
deriving instance ToExpr for Xmm
deriving instance ToExpr for XmmOp
deriving instance ToExpr for Op

-- Only the current walk retains a page. The proof of the lookup is shared by
-- every instruction that fits. Other code still uses byte-by-byte reduction.
structure CachedPage where
  code : Expr
  base : Nat
  bytes : CodePage
  fetch : Expr

private def page? (cache : IO.Ref (Option CachedPage)) (code : Expr) (pc : Nat) : MetaM (Option CachedPage) := do
  if let some p ← cache.get then
    if p.code == code && p.base ≤ pc && pc < p.base + p.bytes.size then return some p
  if code.hasFVar || code.hasMVar then return none
  let source ← if code.isConst then unfoldDefinition? code else pure (some code)
  let some (file, layout) := source.bind (·.app2? ``Exe.code) | return none
  let segments := mkApp (mkConst ``Layout.segments) layout
  let lookup := mkApp3 (mkConst ``CodePage.locate) file (mkNatLit pc) segments
  let_expr Option.some _ value := (← whnf lookup) | return none
  let_expr CodePage.mk data offset size := (← whnf value) | return none
  let some n ← getNatValue? (← whnf size) | return none
  let some k ← getNatValue? (← whnf offset) | return none
  let some bytes ← getNatValue? (← whnf data) | return none
  let page := mkApp3 (mkConst ``CodePage.mk) data (mkNatLit k) (mkNatLit n)
  let found ← mkEqRefl (← mkAppM ``Option.some #[page])
  let fetch := mkApp5 (mkConst ``CodePage.fetch) file layout (mkNatLit pc) page found
  let p : CachedPage := ⟨code, pc, ⟨bytes, k, n⟩, fetch⟩
  cache.set (some p)
  return some p

def prove (code : Expr) (pc : Nat) (cache : IO.Ref (Option CachedPage)) :
    MetaM (Except MessageData (Expr × Expr × Expr)) := withTransparency .all do
  let page ← page? cache code pc
  let mut front : DecodeState := .opcode {}
  let mut seen : Array String := #[]
  for offset in [:15] do
    let bytePc := (pc + offset) % 2^64
    let here := page.filter fun p => pc + offset < p.base + p.bytes.size
    let n ← if let some p := here then
        pure (p.bytes.byte (pc - p.base + offset)).val
      else do
        let atByte := toExpr (BitVec.ofNat 64 bytePc)
        let found ← whnf (mkApp code atByte)
        if found.isAppOfArity ``Option.none 1 then
          return .error m!"rivet_step: no executable byte at 0x{hex bytePc} (fetching instruction at 0x{hex pc})"
        unless found.isAppOfArity ``Option.some 2 do
          return .error m!"rivet_step: could not evaluate code byte at 0x{hex bytePc} (is `code` concrete?)"
        let some n ← getNatValue? (← whnf (mkApp2 (mkConst ``Fin.val) (mkNatLit 256) (found.getArg! 1)))
          | return .error m!"rivet_step: could not evaluate code byte at 0x{hex bytePc} (is `code` concrete?)"
        pure n
    seen := seen.push (if n < 16 then s!"0{hex n}" else hex n)
    match feed front (Fin.ofNat 256 n) with
    | .reject =>
      let bytes := " ".intercalate seen.toList
      return .error m!"rivet_step: unsupported or invalid instruction at 0x{hex pc} (bytes: {bytes})"
    | .more next => front := next
    | .done finish =>
      let op := finish (BitVec.ofNat 64 (pc + offset + 1))
      let result := toExpr (some (offset + 1, op))
      let refl ← mkEqRefl result
      -- If the last byte is in the page, so is the whole instruction.
      let proof := match here with
        | some p => mkApp3 p.fetch (mkNatLit (pc - p.base)) result.appArg! refl
        | none => refl
      return .ok (toExpr op, mkNatLit (offset + 1), proof)
  return .error m!"rivet_step: instruction at 0x{hex pc} exceeds 15 bytes"
end

end Fetch

end Rivet.Internal
end
