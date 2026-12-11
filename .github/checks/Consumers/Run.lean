module
import Turing.Machine.PartialRun

example : Turing.PartialRun.advance (fun n : Nat => some (n + 1)) 0 3 = some 3 := rfl

set_option warningAsError true in
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic Turing.Theory.ZF.Axioms
