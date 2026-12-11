module
import Turing.Calculus.CGB2.Enumerator

set_option warningAsError true in
assert_not_imported Cryptids.Zf173.Core.TuringMachine Cryptids.Semantics.Zf173.CGB2Core

open Turing.Calculus.CGB2

-- The command's operands and its unconsumed tail retain their encoded order.
example : cDecodeStep (cWrapCmd (.ax 0 1 0) 0) = (.ax 0 1 0, 0) := by decide

example : cStepCmd .shift ⟨1, 0, 0, 0⟩ = none := rfl

-- When the AX index meets the updated depth, execution fetches a replacement
-- depth from the tail and clears the current formula.
example :
    (cStepPl (cWrapCmd (.ax 0 0 0) (cPair 1 0)) ⟨0, 0, 0, 0⟩).map
        (fun (tail, memory) => (tail, memory.d, memory.t)) = some (0, 1, 0) := rfl

example : Turing.Machine.Simulation.Terminates cEnumStep cInitStore ↔ CGB2Proof 1 :=
  cEnumHalts_iff_cGB2Inconsistent
