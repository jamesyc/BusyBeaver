module
public import I0469.InternalForcingTransfer
public import I0469.InternalForcingForwardArithmetic

@[expose] public section
namespace PalomarI0469.HereditaryReader
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SourceBase I0451.Omega ZF207.OmegaInterpretation
open NativeInternalLogic (searchedTheory)

private instance {V : Type} [SetStructure V] : TransitiveClass (HereditarilyRegular : V → Prop) :=
  ⟨hereditary_mem, hereditary_definable⟩

private theorem rank_of_proof {σ : ArithmeticSentence} (proof : searchedTheory ⊢ sentence σ) :
    RankChoiceTheory.theory ⊢ arithmeticTranslation.translate σ := by
  apply SetTheory.complete.{0}
  intro V _ _ rank
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := RankChoiceTheory.theory) rank
  let emitted : V↓[ℒₛₑₜ] ⊧* NativeModelSoundness.emittedTheory := models_of_subtheory (U := RankChoiceTheory.theory) rank
  let native : V↓[ℒₛₑₜ] ⊧* NativeTheory.theory := models_of_subtheory (U := NativeModelSoundness.emittedTheory) emitted
  let : searchedTheory ⪯ NativeTheory.theory := NativeInternalLogic.searched_weaker_than_native
  have searched : V↓[ℒₛₑₜ] ⊧* searchedTheory := models_of_subtheory (U := NativeTheory.theory) native
  let base := NativeFoundation.native_bare (V := V)
  let := base.wf_nonempty
  let := base.wf_zf
  have regular : ∀ A : V, (∃ x, x ∈ A) → ∃ x ∈ A, ∀ y ∈ A, y ∉ x := by
    simpa [FFL.FirstOrder.models_iff,isNonempty,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def] using
      (Theory.models V (𝗕𝗦𝗧 : SetTheory) BasicSetTheory.foundation)
  have omega : HereditarilyRegular (ω : V) := (hereditary_iff_hull base _).mpr fun A _ => regular A
  apply (ArithmeticAbsoluteness.models_iff omega σ).mp
  apply (translated_models σ).mpr
  exact (sentence_models base σ).mp (models_of_provable searched proof)

/-- This is an unconditional presentation of the arithmetic consequences
of the ordinary rank-and-choice theory. -/
theorem companion_exact_rank (σ : ArithmeticSentence) :
    companion ⊢ σ ↔ arithmeticConsequences RankChoiceTheory.theory ⊢ σ := by
  apply ExplicitTarget.enumeration_proofs
  intro φ
  rw [enumeration_eval, ← quote_sentence, Bootstrapping.provable_iff_provable]
  exact ⟨rank_of_proof, proof_of_rank⟩

/-- Reverse model construction preserving arithmetic. It is enough to
preserve the interpreted omega theory on externally countable grounds. -/
def PreservesArithmetic : Prop :=
  ∀ (M : Type) [SetStructure M] [Nonempty M] [Countable M] [M↓[ℒₛₑₜ] ⊧* RankChoiceTheory.theory],
    ∃ (N : Type) (_ : Nonempty N) (s : SetStructure N),
      letI := s
      N↓[ℒₛₑₜ] ⊧* I0Theory.zfcI0 ∧ ∀ φ : ArithmeticSentence,
        M↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔ N↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ

theorem companion_exact_i0 (preserves : PreservesArithmetic) (σ : ArithmeticSentence) :
    companion ⊢ σ ↔ arithmeticConsequences I0Theory.zfcI0 ⊢ σ := by
  rw [companion_exact_rank,arithmeticConsequences_exact,arithmeticConsequences_exact]
  refine ⟨ForwardConsistency.arithmetic_to_i0 σ, fun proof => ?_⟩
  apply CountableSetModels.complete
  intro M _ _ _ _
  obtain ⟨N,ne,s,model,agrees⟩ := preserves M
  letI := s
  letI := ne
  exact (agrees σ).mpr (models_of_provable model proof)

/-- Under arithmetic preservation the fixed companion presents the
target's arithmetic theory, and PA proves the corresponding internal
consistency transfer for this specific proof predicate. -/
theorem target_presentation_and_transfer (preserves : PreservesArithmetic) :
    (∀ σ : ArithmeticSentence, companion ⊢ σ ↔ arithmeticConsequences I0Theory.zfcI0 ⊢ σ) ∧
    𝗣𝗔 ⊢ searchedTheory.consistent.val 🡒 companion.standardProvability.con :=
  ⟨companion_exact_i0 preserves,
    ConsistencyProofTransport.pa_transfer_of_refutations (fun _ _ _ => compile)⟩

end PalomarI0469.HereditaryReader
