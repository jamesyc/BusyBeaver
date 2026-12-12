module
public import Berkeley_279.Proof.Nonhalting
public import Berkeley_279.Interpretation.Completeness
@[expose] public section

namespace Berkeley_279
open Turing.Machine.Packed

/-- Exact consistency calibration of the literal 279-state machine. -/
theorem nonhalting_iff_consistency :
    (¬Turing.PartialRun.Halts (Turing.Machine.Packed.step Machine.machine) blank) ↔ Theory.Consistent :=
  Search.blank_nonhalting_iff_consistent.trans
    (Interpretation.consistent_iff_graph.trans Theory.graph_berkeley_equiConsistent)

theorem exactMachineConsistency : MachineConsistencyGoal := nonhalting_iff_consistency

end Berkeley_279
