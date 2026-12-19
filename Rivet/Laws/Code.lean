module
public import Rivet.Interpreter.Machine
@[expose] public section
namespace Rivet

def MachineState.Holds (s : MachineState) (code : Code) : Prop :=
  ∀ address byte, code address = some byte → s.code address = some byte

namespace Internal

theorem MachineState.Holds.of_eq {t u : MachineState} {code : Code} (same : t.code = u.code)
    (holds : u.Holds code) : t.Holds code :=
  fun address byte fetched => same ▸ holds address byte fetched

end Internal
end Rivet
