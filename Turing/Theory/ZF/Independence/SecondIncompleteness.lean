module
public import Turing.Logic.ArithmeticCalibration
public import Turing.SetTheory.Omega.Translation
@[expose] public section
/-! # Second incompleteness for ZF through a calibrated arithmetic theory

Foundation proves Gödel's second incompleteness theorem for arithmetic theories.
ZF's language has no numeral terms, so the argument for ZF goes through an
arithmetic theory `T`:

* `T` extends `𝗜𝚺₁` and has a Δ₁ axiom set;
* `T` is consistent if ZF is;
* ZF proves that `¬φ` implies `T`'s consistency read in ω (equivalently, a
  `T`-refutation read in ω implies `φ`);
* every arithmetic sentence that ZF proves in ω is a theorem of `T`.

Then a consistent ZF does not refute `φ`: otherwise ZF proves `T`'s consistency in
ω, and `T` proves its own consistency. -/
namespace Turing.Independence
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open Turing.OmegaInterpretation

/-- The calibration premises for an arithmetic theory `T` and a sentence `φ`. -/
abbrev Calibration (T : ArithmeticTheory) [T.Δ₁] (φ : SetTheorySentence) :=
  Turing.Logic.ArithmeticCalibration (𝗭𝗙 : SetTheory) arithmeticTranslation.translate T φ

/-- A consistent ZF does not refute a calibrated sentence. -/
theorem neg_unprovable_of_calibration {T : ArithmeticTheory} [T.Δ₁] {φ : SetTheorySentence}
    (hT : Calibration T φ) [hZF : Consistent (𝗭𝗙 : SetTheory)] :
    ¬ (𝗭𝗙 : SetTheory) ⊢ ∼φ := hT.neg_unprovable hZF

end Turing.Independence
