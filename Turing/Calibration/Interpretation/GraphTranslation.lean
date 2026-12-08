module
public import Turing.Calibration.Interpretation.ArithmeticTemplates
public import Turing.Calibration.Interpretation.CraigPadding
@[expose] public section

namespace Turing.Calibration

open Turing.Equations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Arithmetic.Interpretation

theorem translation_closed (φ : ArithmeticSentence) :
    shift GraphLanguage (⌜kaxP filterInterpretation φ⌝ : Nat) = ⌜kaxP filterInterpretation φ⌝ := by
  rw [quote_kaxP]
  exact kax_shift filterInterpretation (Sentence.quote_isSemiformula₀ φ) (Sentence.shift_quote φ)

noncomputable def translatedSentence (φ : ArithmeticSentence) : FFL.FirstOrder.Sentence GraphLanguage :=
  Classical.choose (Turing.Arithmetic.Craig.sentence_of_closedCode (kaxP filterInterpretation φ) (translation_closed φ))

theorem translatedSentence_spec (φ : ArithmeticSentence) :
    kaxP filterInterpretation φ = Rewriting.emb (translatedSentence φ) :=
  Classical.choose_spec (Turing.Arithmetic.Craig.sentence_of_closedCode (kaxP filterInterpretation φ) (translation_closed φ))

theorem translatedSentence_quote (φ : ArithmeticSentence) :
    (⌜translatedSentence φ⌝ : Nat) = kax filterInterpretation (⌜φ⌝ : Nat) := by
  rw [Sentence.quote_def,← translatedSentence_spec,quote_kaxP]

noncomputable def translationGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “out source. ∃ b m j i, !qqBvarDef b 0 ∧ !(markAtDef filterInterpretation) m b ∧
    !(JDef filterInterpretation) j b 1 source ∧ !(impGraph GraphLanguage) i m j ∧ !qqAllDef out i”

theorem translation_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₁ (kax (V := M) filterInterpretation) via translationGraph :=
  .mk fun v => by
    simp [translationGraph,kax,jhat,(markAt_defined filterInterpretation).iff,
      (J_defined filterInterpretation).iff,imp.defined.iff]

end Turing.Calibration
