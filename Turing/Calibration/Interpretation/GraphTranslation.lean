module
public import Turing.Calibration.Interpretation.ArithmeticTemplates
public import Turing.Arithmetic.Interpretation.Companion
@[expose] public section

namespace Turing.Calibration

open Turing.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Arithmetic.Interpretation

abbrev translation_closed := Companion.translation_closed filterInterpretation
noncomputable abbrev translatedSentence := Companion.translatedSentence filterInterpretation
abbrev translatedSentence_spec := Companion.translatedSentence_spec filterInterpretation
abbrev translatedSentence_quote := Companion.translatedSentence_quote filterInterpretation
noncomputable abbrev translationGraph := Turing.Arithmetic.Interpretation.translationGraph filterInterpretation

theorem translation_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₁ (kax (V := M) filterInterpretation) via translationGraph :=
  Turing.Arithmetic.Interpretation.translation_defined filterInterpretation

end Turing.Calibration
