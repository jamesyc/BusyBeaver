module
import Turing.Theory.I0.Reverse

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank Turing.Theory.I0 Turing.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [Countable V]

example (model : V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) :
    ∃ (M : Type) (_ : Nonempty M) (s : SetStructure M), letI := s
      M↓[ℒₛₑₜ] ⊧* zfcI0 ∧ ∀ φ : ArithmeticSentence,
        V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔
        M↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ :=
  exists_i0_model_preserving_arithmetic model
