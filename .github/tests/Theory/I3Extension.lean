module
import Turing.Theory.I3.Extension

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I3.NamedModels Turing.Theory.I3.Model

open Turing.Logic.Membership

example (base : Theory) (p : Formula) :
    Turing.Theory.I3.Membership.withI3 base p = (base p ∨ p = Turing.Theory.I3.i3Axiom) := rfl
