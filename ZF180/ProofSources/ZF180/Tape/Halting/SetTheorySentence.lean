module
public import ZF180.Tape.History
public import ZF192Support.SetTheory.Omega.Translation

@[expose] public section
namespace ZF180
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory ZF192Support.OmegaInterpretation

/-- The literal halting predicate read in the natural numbers of ZF. -/
def literal180PhysicalSentence : SetTheorySentence :=
 arithmeticTranslation.translate BinaryTape.physicalHaltSentence
end ZF180
