module
public import Turing.Logic.Renaming
public import Turing.Logic.Membership.Deduction

namespace Turing.Logic.FirstOrder

export Turing.Logic.Membership (Theory)

namespace Theory
export Turing.Logic.Membership.Theory
  (Derives Consistent add discharge consistent_add_iff_not_derives_neg consistent_add_iff either_extension add_bounded fresh_to_head
   witness_consistent)

namespace Derives
export Turing.Logic.Membership.Theory.Derives
  (of_axiom mono close_pair app conj explode allE exI map neg_elim)
end Derives
end Theory

end Turing.Logic.FirstOrder
