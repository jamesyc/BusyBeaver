module
public import Turing.Theory.I3.Sentence
public import Turing.Logic.Membership.Extensions
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3.Membership

/-- Extend any axiom predicate in the membership language by the I₃ sentence. -/
def withI3 (base : Turing.Logic.Membership.Theory) : Turing.Logic.Membership.Theory :=
  Turing.Logic.AxiomSet.adjoin base i3Axiom

end Turing.Theory.I3.Membership
