module
public import ZF192Support.Execution.Registers.Commands.AX.PlanRows0
public import ZF192Support.Execution.Registers.Commands.AX.PlanRows1
public import ZF192Support.Execution.Registers.Commands.AX.PlanRows2
public import ZF192Support.Machine.RegisterProgram.CommandLayout
public import ZF192Support.Execution.Registers.Commands.AX.Symbolic

@[expose] public section

namespace ZF192Support.NativeAXSymbolic
open RegisterMachine.Source.CommandLayout

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The final assembly segment ends at the first row of the gate. -/
def finalAssembly : CheckedAssembly 3870 axGateEntry :=
  CheckedAssembly.decode 21 3870 axGateEntry (by decide +kernel)

/-- The checked register operations that build the heads and gate. -/
def axOperations : List Op :=
    assembly00.operations ++ assembly01.operations ++ assembly02.operations ++ assembly03.operations ++ assembly04.operations ++
    assembly05.operations ++ assembly06.operations ++ assembly07.operations ++ assembly08.operations ++ assembly09.operations ++
    assembly10.operations ++ assembly11.operations ++ finalAssembly.operations

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem axAssemblyResult : run axOperations initial = some actualResult := by decide +kernel

end ZF192Support.NativeAXSymbolic
