module
import Turing.Logic.ArithmeticCalibration
import Turing.SetTheory.Omega.Translation


open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment

example {T : ArithmeticTheory} [T.Δ₁] {claim : SetTheorySentence}
    (calibrated : Turing.Logic.ArithmeticCalibration (𝗭𝗙 : SetTheory)
      Turing.OmegaInterpretation.arithmeticTranslation.translate T claim)
    [Consistent (𝗭𝗙 : SetTheory)] : ¬ (𝗭𝗙 : SetTheory) ⊢ ∼claim :=
  calibrated.neg_unprovable inferInstance
