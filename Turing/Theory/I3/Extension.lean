module
public import Turing.Theory.I3.Sentence
public import Turing.Logic.Membership.Extensions
@[expose] public section

namespace Turing.Theory.I3

/-- Extend any axiom predicate in the membership language by the I₃ sentence. -/
def withI3 (base : Turing.Logic.Membership.Theory) : Turing.Logic.Membership.Theory :=
  base.extend (· = i3Axiom)

end Turing.Theory.I3

namespace Turing.Logic.FirstOrder
export Turing.Theory.I3 (withI3)
end Turing.Logic.FirstOrder
