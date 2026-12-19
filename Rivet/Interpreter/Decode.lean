module
public import Rivet.Interpreter.Syntax

@[expose] public section
namespace Rivet

abbrev Code := BitVec 64 → Option (Fin 256)

def Code.ofBytes (base : BitVec 64) (bytes : List (Fin 256)) : Code := fun address =>
  if base.toNat ≤ address.toNat then bytes[address.toNat - base.toNat]? else none

end Rivet
