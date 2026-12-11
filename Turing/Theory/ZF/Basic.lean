module
public import Turing.Logic.Membership.SigmaReading
public import Turing.Theory.ZF.Axioms

open Turing.Logic.Membership

/-! Arithmetic terms and arithmetic soundness for first-order ZF. -/

@[expose] public section

namespace Turing.Theory.ZF

open Turing.Logic.FirstOrder

abbrev RepresentsArithmetic := sigmaReading.Represents Axiom

abbrev ArithmeticSigma1Sound := sigmaReading.Sound Axiom

end Turing.Theory.ZF
