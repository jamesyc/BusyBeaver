module
public import Turing.Logic.Membership
@[expose] public section

namespace Turing.Logic.Membership

/-- Equality reflexivity. -/
def fixedRefl : Formula := (.all (.eq 0 0))

/-- Equality symmetry. -/
def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

/-- Equality transitivity. -/
def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

/-- Membership respects equality in both arguments. -/
def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

end Turing.Logic.Membership
