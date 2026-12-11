module
import Turing.Theory.I3.Extension

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I3.Axiom Turing.Theory.I3.Model

open Turing.Logic.Membership

example (base : Theory) (p : Formula) :
    Turing.Theory.I3.withI3 base p = (base p ∨ p = Turing.Theory.I3.i3Axiom) := rfl

example : Turing.Logic.FirstOrder.withI3 = Turing.Theory.I3.withI3 := rfl
