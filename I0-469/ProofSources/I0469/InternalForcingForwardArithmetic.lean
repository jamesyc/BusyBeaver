module
public import I0469.InternalForcingAbsoluteness
public import I0469.I0Nonhalting

@[expose] public section
namespace PalomarI0469.ForwardConsistency
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open RelativeHierarchy I0Witness ZF207.OmegaInterpretation

/-- Every arithmetic theorem of rank + DC holds in ZFC + I₀. The model
built at a limit height is a transitive inner class containing the
original omega; its own natural numbers therefore suffice. -/
theorem arithmetic_to_i0 (φ : ArithmeticSentence)
    (proof : RankChoiceTheory.theory ⊢ arithmeticTranslation.translate φ) :
    I0Theory.zfcI0 ⊢ arithmeticTranslation.translate φ := by
  apply SetTheory.complete.{0}
  intro V _ _ model
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := I0Theory.zfcI0) model
  have choice := model.models_set (show Axiom.choice ∈ I0Theory.zfcI0 from .inl (.inr rfl))
  have i0 := model.models_set (show I0Theory.i0SetAxiom ∈ I0Theory.zfcI0 from .inr rfl)
  obtain ⟨_,_,_,_,_,_,w⟩ := models_iff_witness.mp i0
  rcases rank_model_at_witness w choice (no_new_diagonal_subsets V) with here | ⟨Y,k,inner⟩
  · exact models_of_provable here proof
  · let := class_zf (extensionBase Y k)
    have omega := TransitiveClass.ContainsOmega.omega_mem (P := I0451.Logic.ZFModel.RelativeConstructible (extensionBase Y k))
    exact (ArithmeticAbsoluteness.models_iff omega φ).mp (models_of_provable inner proof)

end PalomarI0469.ForwardConsistency
