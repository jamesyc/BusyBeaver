module
public import Turing.SetTheory.Rank.FoundationRankChoice
public import Turing.Theory.I0.Iteration.ReverseModel

public section

open Turing.OmegaInterpretation

open Turing.SetTheory Turing.SetTheory.Choice
namespace Turing.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank Turing.SetTheory.Choice Turing.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V]

/-- Every countable model of the rank self-embedding theory with pointed
dependent choice has an arithmetic-equivalent model of ZFC with I₀. -/
theorem exists_i0_model_preserving_arithmetic [Countable V]
    (model : V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) :
    ∃ (M : Type) (_ : Nonempty M) (s : SetStructure M), letI := s
      M↓[ℒₛₑₜ] ⊧* zfcI0 ∧ ∀ φ : ArithmeticSentence,
        V↓[ℒₛₑₜ] ⊧ Turing.OmegaInterpretation.arithmeticTranslation.translate φ ↔
        M↓[ℒₛₑₜ] ⊧ Turing.OmegaInterpretation.arithmeticTranslation.translate φ := by
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ h => model.models_set (.inl h)⟩
  exact Turing.SetTheory.Forcing.models_i0_preserving_arithmetic model

end Turing.Theory.I0
