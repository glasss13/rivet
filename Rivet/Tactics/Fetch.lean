module
public import Rivet.Laws.Code
public meta import Rivet.Interpreter.Decode
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Closure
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

initialize decoded : EnvExtension (Std.HashMap (Expr × Nat) (Expr × Expr × Expr)) ← registerEnvExtension (pure {}) (asyncMode := .local)

def prove (code : Expr) (pc : Nat) : MetaM (Except MessageData (Expr × Expr × Expr)) := withTransparency .all do
  if let some known := (decoded.getState (← getEnv))[(code, pc)]? then return .ok known
  let mut front : DecodeState := .opcode {}
  let mut bytes := #[]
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
    bytes := bytes.push n
    match feed front (Fin.ofNat 256 n) with
    | .reject =>
      let dump := " ".intercalate (bytes.toList.map fun b => if b < 16 then s!"0{hex b}" else hex b)
      return .error m!"rivet_step: unsupported or invalid instruction at 0x{hex pc} (bytes: {dump})"
    | .more next => front := next
    | .done finish =>
      let op := finish (BitVec.ofNat 64 (pc + offset + 1))
      let result := toExpr (some (offset + 1, op))
      let instruction := mkApp4 (mkConst ``InstructionAt) code (toExpr (BitVec.ofNat 64 pc)) (mkNatLit (offset + 1)) (toExpr op)
      let known := (toExpr op, mkNatLit (offset + 1), ← mkAuxTheorem instruction (← mkEqRefl result) (zetaDelta := true))
      modifyEnv (decoded.modifyState · (·.insert (code, pc) known))
      return .ok known
  return .error m!"rivet_step: instruction at 0x{hex pc} exceeds 15 bytes"
end

end Fetch

end Rivet.Internal
end
