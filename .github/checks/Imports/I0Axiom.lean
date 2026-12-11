module
import Turing.Theory.I0.Axiom

open FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option warningAsError true in
assert_not_imported Turing.Theory.I0 Turing.Theory.I3.Axiom

example : SetTheorySentence := Turing.Theory.I0.i0SetAxiom
