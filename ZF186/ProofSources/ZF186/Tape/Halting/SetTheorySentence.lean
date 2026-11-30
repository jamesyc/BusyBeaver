module
public import ZF186.Tape.History
public import ZF192Support.SetTheory.Omega.Translation

@[expose] public section
namespace ZF186
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory ZF192Support.OmegaInterpretation

/-- The literal halting predicate read in the natural numbers of ZF. -/
def literal186PhysicalSentence : SetTheorySentence :=
 arithmeticTranslation.translate BinaryTape.physicalHaltSentence
end ZF186
