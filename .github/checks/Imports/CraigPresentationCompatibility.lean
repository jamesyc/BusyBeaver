module
import Turing.Calibration.Interpretation.EnumeratedTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.Craig

noncomputable example (check : CertificateCheck) : (paddedTheory check).Δ₁ := inferInstance

example (check : CertificateCheck) (p : ArithmeticSentence) (certificate : Nat)
    (accepted : check.formula.val.Evalb ![(⌜p⌝ : Nat), certificate]) :
    paddedTheory check ⊢ p :=
  proves_of_certificate check p certificate accepted

example (check : CertificateCheck) {p : ArithmeticSentence} (member : p ∈ paddedTheory check) :
    ∃ source : ArithmeticSentence, ∃ witness : Nat,
      p = source ⋏ verums witness ∧ check.formula.val.Evalb ![(⌜source⌝ : Nat), witness] :=
  unpad check member
