module
public import Turing.Logic.Membership.FirstOrder
public import Turing.Logic.Membership.Renaming

@[expose] public section
namespace Turing.Logic.FirstOrder

export Turing.Logic.Membership
  (lift_comp rename_comp rename_identity rename_agree rename_closed rename_bounded bound_weaken
   formula_bounded rename_shift rename_shift_comp rename_subst allPrefix_bound)

namespace Row
export Turing.Logic.Membership.Row (rename)
end Row

namespace ND
export Turing.Logic.Membership.ND (rename)
end ND

end Turing.Logic.FirstOrder
