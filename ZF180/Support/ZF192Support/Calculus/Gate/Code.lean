module
public import ZF192Support.Calculus.Gate.Assignments
public import ZF192Support.Calculus.Generic.Logic

@[expose] public section
namespace ZF192Support.CKernel
open CCodeSoundness

def natCodes : Generic.Codes Nat where
  imp := impCode
  mem := memCode
  eq := eqCode
  all := allCode
  bot := 1

end ZF192Support.CKernel

namespace CCodeSoundness

/-- Appendix A's gate instantiated with the machine's natural-number codes. -/
def negativeMatrixGateCode (matrix target source : Nat) : Nat :=
  ZF192Support.CKernel.natCodes.bundle source target matrix

end CCodeSoundness
