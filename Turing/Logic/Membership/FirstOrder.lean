module
public import Turing.Logic.Membership

/-! First-order names for the membership language and its deduction rules. -/

public section

namespace Turing.Logic.FirstOrder

export Turing.Logic.Membership
  (Formula lift rename shift substMap subst Bound pushValue eval Context ContextSub Row
   shiftContext ND sourceIff allPrefix Closed Neg checkBound checkBound_sound)

namespace Formula
export Turing.Logic.Membership.Formula (bot mem eq and or imp all ex)
end Formula

namespace Row
export Turing.Logic.Membership.Row (seq branches)
end Row

namespace ND
export Turing.Logic.Membership.ND
  (ctx pc ii ie exp ci ce1 ce2 di1 di2 branchPair de wk allI allE exI exE)
end ND

end Turing.Logic.FirstOrder
