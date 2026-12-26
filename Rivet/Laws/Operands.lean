module
public import Rivet.Interpreter.Machine
public import Rivet.Laws.SimpSet
import all Rivet.Interpreter.Machine
import all Rivet.Interpreter.Memory
@[expose] public section
namespace Rivet.Internal
open MachineState Address

attribute [rivet] MachineState.canRead MachineState.canWrite MachineState.readOperand MachineState.writeOperand

attribute [rivet] Reg8.parent Reg8.offset Reg16.parent Reg32.parent

attribute [rivet] Width.accumulator

attribute [rivet] Address.evaluate Scale.value Option.elim_some Option.elim_none

attribute [rivet] Width.bytes Width.bits

attribute [rivet] Condition.holds ExecutionStatus.running.injEq ExecutionStatus.exited.injEq

attribute [rivet] XmmOp.result

end Rivet.Internal
