module
public import I0_387.Machine
public import Turing.Machine.Offset

@[expose] public section
namespace I0_387
open Turing.Machine.Offset

/-- Both complete tape halves, nearest bit first. -/
def startupConfig : Config := ⟨202, 2, 0x7f5fdaab9fffffffffffffd3⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem startup : Turing.PartialRun.advance (Turing.Machine.Offset.step offsetMachine) offsetBlank 15152 = some startupConfig := by
  decide +kernel

theorem halts_iff_startup : offsetBlankHalts ↔ Turing.PartialRun.Halts (Turing.Machine.Offset.step offsetMachine) startupConfig :=
  Turing.PartialRun.halts_iff_of_advance startup

end I0_387
