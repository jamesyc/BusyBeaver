module
public import Turing.SetTheory.Rank.FoundationRankChoice
public import Turing.Theory.I0.Iteration.ReverseModel

public section
namespace Turing.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank Turing.SetTheory.Choice Turing.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V]

private theorem coded_model_of_rankChoice (model : V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) :
    V↓[ℒₛₑₜ] ⊧* RankChoiceTheory.theory := by
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ h => model.models_set (.inl h)⟩
  have dc := model.models_set (show pointedSentence ∈ rankChoiceTheory from .inr (.inl rfl))
  have rank := model.models_set (show rankEmbeddingSentence ∈ rankChoiceTheory from .inr (.inr rfl))
  constructor
  rintro σ (base | dependent | embedding)
  · exact model.models_set (.inl base)
  · change σ = InternalChoice.pointedSentence at dependent
    exact dependent.symm ▸ InternalChoice.models_iff_pointed.mpr (models_iff_pointed.mp dc)
  · change σ = RankStatement.rankEmbeddingSentence at embedding
    exact embedding.symm ▸ rank

/-- Every countable model of the rank self-embedding theory with pointed
dependent choice has an arithmetic-equivalent model of ZFC with I₀. -/
theorem exists_i0_model_preserving_arithmetic [Countable V]
    (model : V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) :
    ∃ (M : Type) (_ : Nonempty M) (s : SetStructure M), letI := s
      M↓[ℒₛₑₜ] ⊧* zfcI0 ∧ ∀ φ : ArithmeticSentence,
        V↓[ℒₛₑₜ] ⊧ Turing.OmegaInterpretation.arithmeticTranslation.translate φ ↔
        M↓[ℒₛₑₜ] ⊧ Turing.OmegaInterpretation.arithmeticTranslation.translate φ := by
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ h => model.models_set (.inl h)⟩
  exact Turing.SetTheory.Forcing.models_i0_preserving_arithmetic (coded_model_of_rankChoice model)

end Turing.Theory.I0
