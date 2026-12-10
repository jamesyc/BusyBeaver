module
public import Turing.Logic.Membership.SigmaReading
public import Turing.Theory.I3.Axiom
@[expose] public section

namespace Turing.Logic.FirstOrder

abbrev RepresentsArithmetic := sigmaReading.Represents ZFCI3Axiom

abbrev ArithmeticSigma1Sound := sigmaReading.Sound ZFCI3Axiom

end Turing.Logic.FirstOrder
