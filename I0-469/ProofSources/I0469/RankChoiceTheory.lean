module
public import I0469.RankConstruction
public import I0469.InternalChoice
public import I0469.NativeModelSoundness

@[expose] public section
namespace PalomarI0469.RankChoiceTheory
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open NativeModelSoundness (emittedTheory)

/-- The ordinary ZF presentation of the two emitted assertions. -/
def theory : SetTheory := (𝗭𝗙 : SetTheory) ∪ ({InternalChoice.pointedSentence} ∪ {RankStatement.rankEmbeddingSentence})

instance : (𝗭𝗙 : SetTheory) ⪯ theory := WeakerThan.ofSubset fun _ h => Or.inl h

instance : 𝗘𝗤 ℒₛₑₜ ⪯ theory := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

private theorem models_emitted {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* theory] :
    V↓[ℒₛₑₜ] ⊧* emittedTheory := by
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := theory) inferInstance
  constructor
  rintro σ (zf | choice | rank)
  · exact Theory.models V 𝗭𝗙 zf
  · change σ = ClosedChoice.sentence at choice
    subst σ
    apply (InternalChoice.sentence_iff_pointed (V := V)).mpr
    exact InternalChoice.models_iff_pointed.mp (Theory.models V theory (Or.inr (.inl rfl)))
  · change σ = RankStatement.sentence at rank
    subst σ
    exact RankStatement.rank_equivalent.mpr (Theory.models V theory (Or.inr (.inr rfl)))

private theorem models_ordinary {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* emittedTheory] :
    V↓[ℒₛₑₜ] ⊧* theory := by
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := emittedTheory) inferInstance
  constructor
  rintro σ (zf | choice | rank)
  · exact Theory.models V 𝗭𝗙 zf
  · change σ = InternalChoice.pointedSentence at choice
    subst σ
    apply (InternalChoice.models_iff_pointed (V := V)).mpr
    exact InternalChoice.sentence_iff_pointed.mp (Theory.models V emittedTheory (Or.inr (.inl rfl)))
  · change σ = RankStatement.rankEmbeddingSentence at rank
    subst σ
    exact RankStatement.rank_equivalent.mp (Theory.models V emittedTheory (Or.inr (.inr rfl)))

instance : emittedTheory ⪯ theory := WeakerThan.ofAxm! fun h => by
  apply SetTheory.complete.{0}
  intro V _ _ _
  letI := models_emitted (V := V)
  exact Theory.models V emittedTheory h

instance : theory ⪯ emittedTheory := WeakerThan.ofAxm! fun h => by
  apply SetTheory.complete.{0}
  intro V _ _ _
  letI := models_ordinary (V := V)
  exact Theory.models V theory h

theorem consistency_iff : Consistent emittedTheory ↔ Consistent theory := by
  rw [consistent_iff_unprovable_bot, consistent_iff_unprovable_bot]
  exact ⟨fun h proof => h (WeakerThan.pbl proof), fun h proof => h (WeakerThan.pbl proof)⟩

theorem nonhalting_of_consistent (consistent : Consistent theory) : ¬ BinaryTape.Halts machine blank :=
  NativeModelSoundness.nonhalting_of_emitted_consistency (consistency_iff.mpr consistent)

end PalomarI0469.RankChoiceTheory
