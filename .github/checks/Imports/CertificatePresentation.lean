module
import Turing.Arithmetic.Presentation.EnumeratedTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.Craig

variable (L : FFL.FirstOrder.Language) [L.Encodable] [L.LORDefinable]

noncomputable example (check : CertificateCheck) : (Language.paddedTheory L check).Δ₁ := inferInstance

example (check : CertificateCheck) (p : FFL.FirstOrder.Sentence L) (certificate : Nat)
    (accepted : check.formula.val.Evalb ![(⌜p⌝ : Nat), certificate]) :
    Language.paddedTheory L check ⊢ p :=
  Language.proves_of_certificate L check p certificate accepted

example (check : CertificateCheck) {p : FFL.FirstOrder.Sentence L}
    (member : p ∈ Language.paddedTheory L check) :
    ∃ source : FFL.FirstOrder.Sentence L, ∃ witness : Nat,
      p = source ⋏ Language.verums L witness ∧
        check.formula.val.Evalb ![(⌜source⌝ : Nat), witness] :=
  Language.unpad L check member
