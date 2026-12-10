module
public import Turing.Logic.Membership.ArithmeticSoundness
public import Turing.Arithmetic.SigmaSyntax
@[expose] public section

namespace Turing.Logic.FirstOrder

/-- Standard and internal readings of the shared restricted arithmetic language. -/
def sigmaReading : Turing.Logic.Membership.ArithmeticReading SigmaFormula where
  closed p := p.bound 0
  standard := SigmaFormula.natEval
  internal := fun p => p.internalEval

end Turing.Logic.FirstOrder
