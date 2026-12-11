module
import Turing.Theory.ZF.Independence.SecondIncompleteness


open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment

example {T : ArithmeticTheory} [T.Δ₁] {claim : SetTheorySentence}
    (calibrated : Turing.Independence.Calibration T claim)
    [Consistent (𝗭𝗙 : SetTheory)] : ¬ (𝗭𝗙 : SetTheory) ⊢ ∼claim :=
  Turing.Independence.neg_unprovable_of_calibration calibrated
