module
public import Turing.Logic.Membership.SigmaReading
public import Turing.Theory.ZF.Axioms

/-! Arithmetic terms and arithmetic soundness for first-order ZF. -/

@[expose] public section

namespace Turing.Theory.ZF

export Turing.Logic.FirstOrder (ArithTerm SigmaFormula)

namespace ArithTerm
export Turing.Logic.FirstOrder.ArithTerm (zero one var add mul bound graph natValue)
end ArithTerm

namespace SigmaFormula
export Turing.Logic.FirstOrder.SigmaFormula (atom conj disj exists_ forallLt bound internalEval natEval)
end SigmaFormula

abbrev sigmaReading := Turing.Logic.FirstOrder.sigmaReading

abbrev RepresentsArithmetic := sigmaReading.Represents Axiom

abbrev ArithmeticSigma1Sound := sigmaReading.Sound Axiom

end Turing.Theory.ZF
