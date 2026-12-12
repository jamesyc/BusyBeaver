module
import Turing.Machine.PartialRun

set_option warningAsError true in
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic Turing.Theory.ZF.Axioms Turing.Theory.I3.NamedModels

example (next : State → Option State) (start : State) :
    Turing.PartialRun.advance next start 0 = some start := rfl

example (start : Nat) : Turing.PartialRun.advance (fun _ => none) start 7 = none := rfl

example : Turing.PartialRun.advance (fun n : Nat => some (n + 1)) 0 3 = some 3 := rfl
