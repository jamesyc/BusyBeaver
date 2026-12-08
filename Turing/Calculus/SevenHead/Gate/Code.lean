module
public import Turing.Calculus.SevenHead.Gate.Assignments
public import Turing.Calculus.SevenHead.Generic.Logic

@[expose] public section
namespace Turing.Calculus.SevenHead
open Turing.Calculus.SevenHead.Codes

def natCodes : Generic.Codes Nat where
  imp := impCode
  mem := memCode
  eq := eqCode
  all := allCode
  bot := 1

end Turing.Calculus.SevenHead

namespace Turing.Calculus.SevenHead.Codes

/-- Appendix A's gate instantiated with the machine's natural-number codes. -/
def negativeMatrixGateCode (matrix target source : Nat) : Nat :=
  Turing.Calculus.SevenHead.natCodes.bundle source target matrix

end Turing.Calculus.SevenHead.Codes
