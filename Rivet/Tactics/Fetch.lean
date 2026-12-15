module
public import Rivet.Interpreter.Decode
public meta import Rivet.Interpreter.Decode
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

def prove (code : Expr) (pc : Nat) : MetaM (Except MessageData (Expr × Expr × Expr)) := withTransparency .all do
  let mut front : DecodeState := .opcode {}
  let mut seen : Array String := #[]
  for offset in [:15] do
    let bytePc := (pc + offset) % 2^64
    let atByte := toExpr (BitVec.ofNat 64 bytePc)
    let found ← whnf (mkApp code atByte)
    if found.isAppOfArity ``Option.none 1 then
      return .error m!"rivet_step: no executable byte at 0x{hex bytePc} (fetching instruction at 0x{hex pc})"
    unless found.isAppOfArity ``Option.some 2 do
      return .error m!"rivet_step: could not evaluate code byte at 0x{hex bytePc} (is `code` concrete?)"
    let some n ← getNatValue? (← whnf (mkApp2 (mkConst ``Fin.val) (mkNatLit 256) (found.getArg! 1)))
      | return .error m!"rivet_step: could not evaluate code byte at 0x{hex bytePc} (is `code` concrete?)"
    seen := seen.push (if n < 16 then s!"0{hex n}" else hex n)
    match feed front (Fin.ofNat 256 n) with
    | .reject =>
      let bytes := " ".intercalate seen.toList
      return .error m!"rivet_step: unsupported or invalid instruction at 0x{hex pc} (bytes: {bytes})"
    | .more next => front := next
    | .done finish =>
      let op := finish (BitVec.ofNat 64 (pc + offset + 1))
      let result := toExpr (some (offset + 1, op))
      return .ok (toExpr op, mkNatLit (offset + 1), ← mkEqRefl result)
  return .error m!"rivet_step: instruction at 0x{hex pc} exceeds 15 bytes"
end

end Fetch

end Rivet.Internal
end
