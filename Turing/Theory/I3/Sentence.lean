module
public import Turing.SetTheory.Classes.CodedSatisfaction
@[expose] public section

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder SetFormula

/-- There is a nonidentity elementary self-embedding at a nonzero
limit rank. Elementarity uses one uniform truth-set formula, including all internally
coded formulas in models with nonstandard natural numbers. -/
def i3Axiom : Formula :=
  (someSet fun w => someSet fun height => someSet fun stage => someSet fun embedding =>
    allOf [
      omegaSet w,
      rank height stage,
      inductiveSet height,
      functionInto embedding stage stage,
      someIn stage fun x => someIn stage fun y => both (graphValue embedding x y) (neg (eq x y)),
      elementaryOnRank w stage embedding
    ]) 0

theorem i3_closed : Closed i3Axiom :=
  (checkBound_sound _ _).mp (by decide +kernel)

end Turing.Theory.I3

namespace Turing.Logic.FirstOrder
export Turing.Theory.I3 (i3Axiom i3_closed)
end Turing.Logic.FirstOrder
