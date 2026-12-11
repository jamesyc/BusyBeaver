module
public import Turing.Theory.Berkeley.Sentence
public import Turing.Logic.Membership.Extensions
public import Turing.Logic.Membership.TheorySemantics
@[expose] public section

namespace Turing.Theory.Berkeley.Membership

/-- Add the Berkeley sentence to an arbitrary membership theory. The chosen
base determines all additional axioms, including any choice principle. -/
def withBerkeley (base : Turing.Logic.Membership.Theory) : Turing.Logic.Membership.Theory :=
  Turing.Logic.AxiomSet.adjoin base berkeleyAxiom

end Turing.Theory.Berkeley.Membership
