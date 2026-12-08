module

public import ZF171.Verification.Canonical
public import ZF171.Enumeration.Simulation

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData

open ZfcIndependentTm ZfcIndependentTm.VMCorrectness
open ConjectureMachines.Zf171 Turing.Calculus.CGB2

/-- From the explicit all-blank Turing machine, through its register, command, and proof layers. -/
theorem halts_iff_cgb2 : candidate.Halts ↔ CGB2Inconsistent := by
  have canon : canonicalState =
      (⟨(⟨21, by decide⟩ : Fin registerDAG.size).cast registerDAG_size,
        storeToRegs cInitStore⟩ : RMState registerCount registerProgramSize) := by
    unfold canonicalState
    congr 1
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
  rw [halts_iff_canonical, canon]
  exact (logicalHalts_iff_enumerator cInitStore).trans cEnumHalts_iff_cGB2Inconsistent

end ZF171.Verification
