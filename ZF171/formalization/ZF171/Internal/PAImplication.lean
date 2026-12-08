module

public import Cryptids.Semantics.PA.Zf173.InternalZFToCGB2
public import ZF171.Internal.CEnumSimArith

/-!
# Object-theory proof in first-order Peano arithmetic

The antecedent is the arithmetized O'Rear proof relation. The consequent is the
translation of the exact table's finite-history sentence into the same language.
-/

@[expose] public section

namespace ZF171.Internal

open FirstOrder FirstOrder.Language
open ConjectureMachines ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open ZF171.Verification

def arithmeticHaltingSentence : PAFormula := bfToPA (sigma1Halts candidate)

theorem pa_proves_inconsistency_implies_halting :
    PAProvable (.imp paZFInconsistent arithmeticHaltingSentence) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro M _ _ v
  rw [← PAM.holdsIn_iff_raw (fun i => ⟨v i⟩)]
  change PAFormula.HoldsIn (fun i => (⟨v i⟩ : PAM M)) paZFInconsistent →
    PAFormula.HoldsIn (fun i => (⟨v i⟩ : PAM M)) (bfToPA (sigma1Halts candidate))
  intro h
  have href := (paZFInconsistent_holdsIn_iff _).mp h
  have hi := mzfInconsistent_to_cInconsistentA href
  have hh := sigma1Halts_of_cInconsistentA (pam_models_PA (M := M)) hi
  apply (holdsIn_bfToPA (sigma1Halts candidate) _ (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)).mpr
  simpa only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (fun i : Fin 0 => (Fin.elim0 i : PAM M)) default] using hh

end ZF171.Internal
