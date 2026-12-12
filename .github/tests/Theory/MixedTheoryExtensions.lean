module
import Turing.Theory.I0.Membership
import Turing.Theory.I3.Extension
import Turing.Theory.Berkeley.Extension

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I0.ZF Turing.Theory.I3.ZF Turing.Theory.Berkeley.ZF

example (base : Turing.Logic.Membership.Theory) : Turing.Logic.Membership.Theory :=
  Turing.Theory.I0.Membership.withI0
    (Turing.Theory.I3.Membership.withI3 (Turing.Theory.Berkeley.Membership.withBerkeley base))
