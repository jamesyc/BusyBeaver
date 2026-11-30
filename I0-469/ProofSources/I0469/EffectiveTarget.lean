module
public import I0469.I0Theory
public import I0469.ArithmeticHalting
public import I0451.Logic.EffectiveTheories

@[expose] public section
namespace PalomarI0469.EffectiveTarget
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Omega
open I0451.Logic (zfExtension)
open I0Theory (zfcI0 i0SetAxiom)
open ZF207.OmegaInterpretation

theorem zfcI0_axioms : zfcI0 = zfExtension (𝗔𝗖 ∪ {i0SetAxiom}) := Set.union_assoc _ _ _

instance : (arithmeticConsequences zfcI0).RE := by
  rw [zfcI0_axioms]
  letI : (𝗔𝗖 ∪ {i0SetAxiom} : SetTheory).RE := .add
    (Theory.RE.ofFinite (Set.finite_singleton _)) (Theory.RE.ofFinite (Set.finite_singleton _))
  infer_instance

/-- The arithmetical proof presentation used for the target's consistency
sentence and its application of the second incompleteness theorem. -/
noncomputable def arithmeticTheory : ArithmeticTheory := (arithmeticConsequences zfcI0).craig

noncomputable instance : arithmeticTheory.Δ₁ := inferInstanceAs ((arithmeticConsequences zfcI0).craig.Δ₁)

noncomputable def consistencySentence : ArithmeticSentence := arithmeticTheory.standardProvability.con

theorem no_proof_of_consistency (consistent : Consistent zfcI0) :
    zfcI0 ⊬ arithmeticTranslation.translate consistencySentence := by
  exact translated_craig_consistency_unprovable consistent

/-- Gödel II uses the transport from nonhalting to consistency proved
in the target theory's arithmetic interpretation. -/
theorem no_nonhalting_proof (consistent : Consistent zfcI0)
    (transport : arithmeticConsequences zfcI0 ⊢ (∼arithmeticHalting.val) 🡒 consistencySentence) :
    zfcI0 ⊬ ∼setHalting := by
  intro proof
  have negated : arithmeticTranslation.translate (∼arithmeticHalting.val) = ∼setHalting :=
    (arithmeticTranslation.translate : ArithmeticSentence →ˡᶜ SetTheorySentence).map_neg' _
  have read : arithmeticConsequences zfcI0 ⊢ ∼arithmeticHalting.val :=
    (arithmeticConsequences_exact _).mpr (negated.symm ▸ proof)
  exact no_proof_of_consistency consistent ((arithmeticConsequences_exact _).mp (transport ⨀ read))

end PalomarI0469.EffectiveTarget
