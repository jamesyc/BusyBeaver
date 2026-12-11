module
public import Turing.Theory.Berkeley.Extension
public import Turing.Theory.ZF.Axioms

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Theory.Berkeley

/-- ZF with the displayed Berkeley sentence. No choice axiom is added. -/
def zfBerkeley : Turing.Logic.Membership.Theory := Turing.Theory.Berkeley.Membership.withBerkeley Turing.Theory.ZF.Axiom

end Turing.Theory.Berkeley
