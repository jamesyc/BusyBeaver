module
public import Turing.Logic.Membership.FirstOrder
public import Turing.Theory.ZF.Axioms

/-! Historical ZF names in the FirstOrder namespace. Import this module explicitly for those aliases. -/

@[expose] public section

namespace Turing.Logic.FirstOrder

export Turing.Theory.ZF
  (fixedRefl fixedSym fixedTrans fixedEqElem fixedExt fixedEmpty fixedPair fixedUnion fixedPower
   fixedOmega fixedFoundation separationFormula functionalityFormula replacementFormula sepIndex
   repAIndex repBIndex repCIndex separationSchema replacementSchema FixedAxiom Axiom Provable
   Consistent Model)

end Turing.Logic.FirstOrder
