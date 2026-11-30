module
public import I0469.NativeFoundation
public import I0451.Omega.RelationalInterpretationAPI

@[expose] public section
namespace PalomarI0469.NativeFoundation

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open SourceBase
open NativeModelSoundness (emittedTheory)

/-- Keep the membership language and restrict quantifiers to the
hereditary well-founded sets of the exact native theory. -/
def wellFoundedTranslation : DirectTranslation NativeTheory.theory ℒₛₑₜ where
  domain := ⟨wfFormula⟩
  rel r := ⟨.rel r Semiterm.bvar⟩
  func f := nomatch f
  func_defined f := nomatch f
  domain_nonempty := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    obtain ⟨x⟩ := (native_bare (V := M)).wf_nonempty
    have found : wfFormula.Evalb ![x.val] := (wfFormula_eval x.val).mpr x.property
    simpa [models_iff, Semiformula.Operator.operator, Semiformula.eval_substs,
      Matrix.vec_single_eq_const, Function.comp_def] using
      (show ∃ y : M, wfFormula.Evalb ![y] from ⟨x.val, found⟩)
  preserve_eq := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
      Matrix.comp_vecCons', Function.comp_def]

private theorem in_domain {M : Type} [SetStructure M] (x : M) :
    wellFoundedTranslation.Dom x ↔ HereditarilyRegular x := wfFormula_eval x

private def domainEquiv (M : Type) [SetStructure M] : wellFoundedTranslation.Model M ≃ WellFoundedPart M where
  toFun x := ⟨x.val, (in_domain x.val).mp x.dom⟩
  invFun x := ⟨x.val, (in_domain x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem structure_agrees (M : Type) [SetStructure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* NativeTheory.theory] :
    Tarski.Structure.ofEquiv (domainEquiv M) = standardStructure (WellFoundedPart M) := by
  apply Tarski.Structure.ext
  · exact funext₃ fun _ f => nomatch f
  · apply funext₃
    intro k r values
    apply propext
    rw [Tarski.Structure.ofEquiv_rel, DirectTranslation.Model.rel_iff]
    cases r with
    | eq =>
      change (values 0).val = (values 1).val ↔ values 0 = values 1
      exact Subtype.ext_iff.symm
    | mem => rfl

private theorem preserves_sentence (M : Type) [SetStructure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* NativeTheory.theory] [Nonempty (WellFoundedPart M)] (σ : SetTheorySentence) :
    M↓[ℒₛₑₜ] ⊧ wellFoundedTranslation.translate σ ↔ (WellFoundedPart M)↓[ℒₛₑₜ] ⊧ σ := by
  have equivalent := Tarski.Structure.ElementaryEquiv.ofEquiv (L := ℒₛₑₜ) (domainEquiv M)
  rw [structure_agrees M] at equivalent
  exact (DirectTranslation.Model.translate_iff (π := wellFoundedTranslation)).trans equivalent.models

/-- The hereditary interpretation translates proofs in ZF with the
two emitted axioms into proofs in the exact native membership theory. -/
def wellFoundedInterpretation : NativeTheory.theory ⊳ emittedTheory where
  trln := wellFoundedTranslation
  interpret_theory σ member := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    letI : Nonempty (WellFoundedPart M) := (native_bare (V := M)).wf_nonempty
    exact (preserves_sentence M σ).mpr ((wellFounded_models_emitted (V := M)).models_set member)

theorem wf_proof_transport {σ : SetTheorySentence} (proof : emittedTheory ⊢ σ) :
    NativeTheory.theory ⊢ wellFoundedTranslation.translate σ :=
  wellFoundedInterpretation.sound proof

end PalomarI0469.NativeFoundation
