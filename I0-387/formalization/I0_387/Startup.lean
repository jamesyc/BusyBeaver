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
theorem startup : run machine 15152 offsetBlank = some startupConfig := by
  decide +kernel

theorem halts_iff_startup : offsetBlankHalts ↔ Halts machine startupConfig :=
  halts_iff_of_run startup

end I0_387
