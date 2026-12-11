module
public import Turing.Logic.Membership.SigmaReading
public import Turing.Theory.I3.ZF
public import Turing.Theory.I3.ZFC

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder
universe u

abbrev RepresentsArithmetic := sigmaReading.{u}.Represents ZFCI3Axiom

abbrev ArithmeticSigma1Sound := sigmaReading.{u}.Sound ZFCI3Axiom

end Turing.Theory.I3
