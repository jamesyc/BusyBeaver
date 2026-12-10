module
public import Turing.Theory.I0
public import Turing.SetTheory.Rank.FoundationRankChoice
public import Turing.Theory.I0.Iteration.Consistency

@[expose] public section

namespace Turing.Theory.I0

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Theory.I0.Iteration

private theorem rankChoice_model_of_coded {V : Type} [SetStructure V] [Nonempty V]
    (model : V↓[ℒₛₑₜ] ⊧* RankChoiceTheory.theory) :
    V↓[ℒₛₑₜ] ⊧* Turing.SetTheory.Rank.rankChoiceTheory := by
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ h => model.models_set (.inl h)⟩
  have choice := model.models_set
    (show InternalChoice.pointedSentence ∈ RankChoiceTheory.theory from .inr (.inl rfl))
  have rank := model.models_set
    (show RankStatement.rankEmbeddingSentence ∈ RankChoiceTheory.theory from .inr (.inr rfl))
  exact Turing.SetTheory.Rank.models_rankChoiceTheory (InternalChoice.models_iff_pointed.mp choice) rank

private theorem rankChoice_consistency_of_coded (h : Consistent RankChoiceTheory.theory) :
    Consistent Turing.SetTheory.Rank.rankChoiceTheory := by
  let : 𝗭𝗙 ⪯ RankChoiceTheory.theory := WeakerThan.ofSubset (fun _ h => .inl h)
  let : 𝗘𝗤 ℒₛₑₜ ⪯ RankChoiceTheory.theory :=
    WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance
  refine consistent_iff_unprovable_bot.mpr fun bad => (consistent_iff_unprovable_bot.mp h) ?_
  apply SetTheory.complete.{0}
  intro V _ _ model
  exact models_of_provable (rankChoice_model_of_coded model) bad

/-- The first limit construction gives the relative consistency of the rank
self-embedding theory with pointed dependent choice. -/
theorem rankChoice_consistency_of_i0 :
    Consistent zfcI0 → Consistent Turing.SetTheory.Rank.rankChoiceTheory :=
  fun h => rankChoice_consistency_of_coded (Iteration.rank_choice_consistency_of_i0 h)

end Turing.Theory.I0
