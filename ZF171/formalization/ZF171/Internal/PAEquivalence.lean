module

public import ZF171.Internal.PAImplication
public import ZF171.Internal.CEnumSoundnessArith
public import Cryptids.Semantics.PA.Zf173.InternalStagesAndHull

/-!
# The exact ZF171 equivalence as a theorem of Peano arithmetic

The right side asserts the existence of a Hilbert proof of contradiction in
O'Rear's presentation of ZF. Both implications hold in all first-order PA
models, including nonstandard models. Completeness yields a PA derivation.
-/

@[expose] public section

namespace ZF171.Internal

open FirstOrder FirstOrder.Language
open ConjectureMachines ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open ZF171.Verification

theorem pa_proves_halting_iff_inconsistent :
    PAProvable (arithmeticHaltingSentence.iff paZFInconsistent) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro M _ _ v
  let w : ℕ → PAM M := fun i => ⟨v i⟩
  rw [← PAM.holdsIn_iff_raw w]
  have hH : PAFormula.HoldsIn w arithmeticHaltingSentence ↔
      PAM M ⊨ sigma1Halts candidate := by
    unfold arithmeticHaltingSentence
    rw [holdsIn_bfToPA (sigma1Halts candidate) _ (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)]
    simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
      (fun i : Fin 0 => (Fin.elim0 i : PAM M)) default]
  have h := hH.trans ((sigma1Halts_iff_cInconsistentA (pam_models_PA (M := M))).trans
    ((Iff.intro cInconsistentA_to_mzfInconsistent mzfInconsistent_to_cInconsistentA).trans
      (paZFInconsistent_holdsIn_iff w).symm))
  exact ⟨h.mp, h.mpr⟩

end ZF171.Internal
