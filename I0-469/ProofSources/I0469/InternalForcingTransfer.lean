module
public import I0469.InternalForcingIncompleteness
public import I0469.InternalForcingCountable
public import I0469.I0Nonhalting

@[expose] public section
namespace PalomarI0469.HereditaryReader
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The reverse construction need only preserve the one Σ₁ statement:
a run that halts at a model's own clock. The input model is countable
externally and can be ill-founded or have nonstandard natural numbers. -/
def PreservesHalting : Prop :=
  ∀ (M : Type) [SetStructure M] [Nonempty M] [Countable M] [M↓[ℒₛₑₜ] ⊧* RankChoiceTheory.theory],
    M↓[ℒₛₑₜ] ⊧ setHalting →
    ∃ (N : Type) (_ : Nonempty N) (s : SetStructure N),
      letI := s
      N↓[ℒₛₑₜ] ⊧* I0Theory.zfcI0 ∧ N↓[ℒₛₑₜ] ⊧ setHalting

theorem rank_proof_of_target_nonhalting (preserves : PreservesHalting)
    (proof : I0Theory.zfcI0 ⊢ ∼setHalting) : RankChoiceTheory.theory ⊢ ∼setHalting := by
  apply CountableSetModels.complete
  intro M _ _ _ _
  have negate (V : Type) [SetStructure V] [Nonempty V] : V↓[ℒₛₑₜ] ⊧ ∼setHalting ↔ ¬ V↓[ℒₛₑₜ] ⊧ setHalting := by
    simp only [models_iff,Semiformula.Realize,LogicalConnective.HomClass.map_neg,LogicalConnective.Prop.neg_eq]
  apply (negate M).mpr
  intro halts
  obtain ⟨N,ne,s,model,h⟩ := preserves M halts
  letI := s
  letI := ne
  have never : ¬ N↓[ℒₛₑₜ] ⊧ setHalting := (negate N).mp (models_of_provable model proof)
  exact never h

theorem assemble_of_arithmetic_preservation (preserves : PreservesHalting) : Standalone.ExactClaim :=
  Standalone.assemble_of_no_nonhalting_proof rank_choice_consistency_of_i0 fun consistent proof =>
    rank_no_nonhalting_proof (rank_choice_consistency_of_i0 consistent) (rank_proof_of_target_nonhalting preserves proof)

end PalomarI0469.HereditaryReader
