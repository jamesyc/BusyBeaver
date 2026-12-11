module
import Turing.Theory.I0.Extension
import Turing.Theory.I3.Foundation
import Turing.Theory.Berkeley.Foundation

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I0.ZF Turing.Theory.I3.ZF Turing.Theory.Berkeley.ZF

open FFL.FirstOrder

example (base : SetTheory) : SetTheory :=
  Turing.Theory.I0.Foundation.withI0
    (Turing.Theory.I3.Foundation.withI3 (Turing.Theory.Berkeley.Foundation.withBerkeley base))
