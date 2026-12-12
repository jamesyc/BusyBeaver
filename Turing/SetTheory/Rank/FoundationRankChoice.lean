module
public import Turing.SetTheory.Rank.FoundationEmbedding
public import Turing.SetTheory.Choice.PointedSentence

/-! The theory of a rank self-embedding with pointed dependent choice. -/
@[expose] public section

open Turing.OmegaInterpretation

namespace Turing.SetTheory.Rank

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Choice

def rankChoiceTheory : SetTheory := 𝗭𝗙 ∪ ({pointedSentence} ∪ {rankEmbeddingSentence})

instance : 𝗭𝗙 ⪯ rankChoiceTheory := WeakerThan.ofSubset fun _ h => .inl h
instance : 𝗘𝗤 ℒₛₑₜ ⪯ rankChoiceTheory := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

theorem models_rankChoiceTheory {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (choice : PointedDC V) (embedding : V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence) :
    V↓[ℒₛₑₜ] ⊧* rankChoiceTheory := by
  constructor
  rintro σ (zf | dependent | rank)
  · exact Theory.models V 𝗭𝗙 zf
  · change σ = pointedSentence at dependent
    simpa only [dependent] using models_iff_pointed.mpr choice
  · change σ = rankEmbeddingSentence at rank
    simpa only [rank] using embedding

end Turing.SetTheory.Rank
