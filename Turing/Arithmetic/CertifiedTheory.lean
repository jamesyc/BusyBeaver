module
public import Turing.Arithmetic.Presentation.CraigPadding
@[expose] public section

/- Compatibility names for clients of the original generic Craig-padding API.
   The construction and proofs now have one implementation in Presentation. -/
namespace Turing.CertifiedTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

export Turing.Arithmetic.Craig (CertificateCheck)
export Turing.Arithmetic.Craig.Language
  (paddedAxiom paddedDefinition padded_defined paddedTheory paddedTheory_delta1
   paddedAxiom_iff verums verums_quote padding_mem proves_of_certificate quote_padding_shape unpad)

abbrev sentence_of_closedCode {L : Language} [L.Encodable] [L.LORDefinable] :=
  Turing.Arithmetic.Craig.Language.sentence_of_closedCode L

theorem shift_quote (L : Language) [L.Encodable] [L.LORDefinable] (p : Sentence L) :
    shift L (⌜p⌝ : Nat) = ⌜p⌝ :=
  Turing.Arithmetic.Craig.Language.shift_sentence L p

end Turing.CertifiedTheory
