module
public import Turing.Arithmetic.Interpretation.StandardAxioms
public import Turing.Arithmetic.Presentation.CraigPadding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-! The effective arithmetic companion of a theory equipped with an interpretation
of arithmetic. A certificate is a proof of the translated arithmetic sentence. -/
@[expose] public section
namespace Turing.Arithmetic.Interpretation.Companion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {Target : Language} [Target.Encodable] [Target.LORDefinable] (ι : Interp Target)

theorem translation_closed (φ : ArithmeticSentence) :
    shift Target (⌜kaxP ι φ⌝ : Nat) = ⌜kaxP ι φ⌝ := by
  rw [quote_kaxP]
  exact kax_shift ι (Sentence.quote_isSemiformula₀ φ) (Sentence.shift_quote φ)

noncomputable def translatedSentence (φ : ArithmeticSentence) : FFL.FirstOrder.Sentence Target :=
  Classical.choose (Turing.Arithmetic.Craig.sentence_of_closedCode (kaxP ι φ) (translation_closed ι φ))

theorem translatedSentence_spec (φ : ArithmeticSentence) :
    kaxP ι φ = Rewriting.emb (translatedSentence ι φ) :=
  Classical.choose_spec (Turing.Arithmetic.Craig.sentence_of_closedCode (kaxP ι φ) (translation_closed ι φ))

theorem translatedSentence_quote (φ : ArithmeticSentence) :
    (⌜translatedSentence ι φ⌝ : Nat) = kax ι (⌜φ⌝ : Nat) := by
  rw [Sentence.quote_def,← translatedSentence_spec,quote_kaxP]

noncomputable def translationGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “out source. ∃ b m j i, !qqBvarDef b 0 ∧ !(markAtDef ι) m b ∧
    !(JDef ι) j b 1 source ∧ !(impGraph Target) i m j ∧ !qqAllDef out i”

theorem translation_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₁ (kax (V := M) ι) via translationGraph ι :=
  .mk fun v => by
    simp [translationGraph,kax,jhat,(markAt_defined ι).iff,
      (J_defined ι).iff,imp.defined.iff]

variable (U : Theory Target) [U.Δ₁]

noncomputable def certificateFormula : 𝚫ᴬ₁.Semisentence 2 :=
  .mkDelta
    (.mkSigma “source evidence. ∃ target, !(translationGraph ι) target source ∧
      !(proof U).sigma evidence target”)
    (.mkPi “source evidence. ∀ target, !(translationGraph ι) target source →
      !(proof U).pi evidence target”)

theorem certificate_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚫ᴬ₁-Relation (fun source evidence : M => Proof U evidence (kax ι source))
      via certificateFormula ι U := .mk <| by
  have check (out source : M) :
      (translationGraph ι).val.Evalb ![out,source] ↔ out = kax ι source :=
    (translation_defined ι (M := M)).iff
  have same (w t : M) : (proof U).pi.val.Evalb ![w,t] ↔ Proof U w t :=
    (Proof.defined (T := U) (V := M)).proper.iff' _ |>.trans Proof.defined.iff
  constructor <;> intro v <;> simp [certificateFormula,check,same]

noncomputable def certificates : Turing.Arithmetic.Craig.CertificateCheck :=
  ⟨certificateFormula ι U,fun M _ _ => (certificate_defined ι U (M := M)).proper⟩

noncomputable def theory : ArithmeticTheory := Turing.Arithmetic.Craig.paddedTheory (certificates ι U)

noncomputable instance : (theory ι U).Δ₁ := Turing.Arithmetic.Craig.paddedTheory_delta1 (certificates ι U)

theorem admitted_certificate (φ : ArithmeticSentence) (evidence : Nat)
    (checked : Proof U evidence (⌜translatedSentence ι φ⌝ : Nat)) :
    theory ι U ⊢ φ := by
  apply Turing.Arithmetic.Craig.proves_of_certificate (certificates ι U) φ evidence
  change (certificateFormula ι U).val.Evalb ![(⌜φ⌝ : Nat),evidence]
  apply (certificate_defined ι U (M := Nat)).df ![(⌜φ⌝ : Nat),evidence] |>.mpr
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,translatedSentence_quote] using checked

theorem theory_admits {φ : ArithmeticSentence} (translated : U ⊢ translatedSentence ι φ) :
    theory ι U ⊢ φ := by
  obtain ⟨evidence,checked⟩ := provable_iff_provable.mpr translated
  exact admitted_certificate ι U φ evidence checked

end Turing.Arithmetic.Interpretation.Companion
