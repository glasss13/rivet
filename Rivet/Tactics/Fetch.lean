module
public import Rivet.Machine.State
public meta import Rivet.Machine.Run
public meta import X86.Encode.Portable
public meta import X86User.Machine.UserConfig
public meta import X86.Decode.Encodable
public meta import Lean.Elab.Tactic.Basic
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
deriving instance ToExpr for X86.Insn.Alignment
deriving instance ToExpr for X86.Insn.Lane
deriving instance ToExpr for X86.Insn.Cond
deriving instance ToExpr for X86.Insn.HighByte
deriving instance ToExpr for X86.Insn.Scale

def propose (code : Expr) (pc : Nat) : MetaM (Except MessageData (X86.Instr × Expr)) := withTransparency .all do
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
    let raw := bytes.toList.map (BitVec.ofNat 8)
    if let some op := X86.decodeBytes (X86.Encode.baseline .long64 Rivet.cpuFeatures) raw then
      return .ok (op, toExpr raw)
  return .error m!"rivet_step: no baseline x86-64 instruction at 0x{hex pc}"
end

end Fetch

end Rivet.Internal
end
