/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.Verification.Canonical
public import ZF171.Internal.ArithInterface
public import ZF171.Interop.RegisterMachine.ArithTransfer
public import ZF171.Interop.RegisterMachine.Tape.Arithmetic

/-! The bootloader lift and assembly of ZF171 arithmetic VM halting. -/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open ZF171.VM.TreeData

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.VMCorrectness
open ZF171.Verification
open ZF171.Interop.RegisterMachine.Tape ZF171.Interop.Machine.DecoderWindow

export ZF171.Interop.Machine (
  pa_two_ne_zero pa_one_mul pa_mul_one pa_two_mul
  pa_pow2_add pa_pow2_ofNat pa_sub_one_add pa_sub_one_add'
  pa_ofNat_div pa_ofNat_mod pa_div_two_mul_add pa_mod_two_mul_add
  pa_ofNat_tri pa_ofNat_cPair pa_ofNat_cFst pa_ofNat_cSnd
  ArithReach pa_definable2_arithReach arithReach_refl arithReach_step
  arithReach_single arithReach_trans ArithHaltsFrom arithHaltsFrom_of_reach
  arithHaltsFrom_of_halted bitsToNat_trimFalse bitsToNat_append bitsToNat_replicate_true)

export ZF171.Interop.RegisterMachine.Tape (
  listCodeA listCodeA_nil listCodeA_cons listCodeA_append
  listCodeA_ofNat winCfgA cfgRC winCfgA_eq_cfgRC
  twStep_arithSound_go twStep_arithSound_halt twRun_arithSound twRun1_arithSound
  twRunHalt_arithSound onesCodeA fileCodeA revFileCodeA
  pa_definableFun2_onesCode onesCodeA_zero onesCodeA_succ_left onesCodeA_succ_right
  onesCodeA_ofNat fileCodeA_append fileCodeA_ofNat arithStepA_cfgRC_R
  arithStepA_cfgRC_L pa_definableFun2_cfgRC arith_scanRight_ones arith_scanLeft_ones
  arith_bubbleZeroRight_ones arith_chainScan arith_bubbleZeroRight_revFile SafeSegA
  arith_bubbleZeroRight_safeSeg arith_decZeroScan_revFile
  arith_decZeroReturn arith_copyShiftAndReturn frameCodeA frameCodeA_ofNat
  arith_rmHalt_sound arith_rmStep_sound arith_haltsFrom_of_rmHalts)

export ZF171.Interop.RegisterMachine (
  arithRMHalts_congr_prog arithRMHalts_perm_iff arithRMHalts_bypass_fwd arithRMHalts_of_rmStepsEq)

namespace ArithBoot

export ZF171.Interop.Machine.ArithBoot (
  zConfigToNat_trim zConfigToNat_of_toConfig_eq arithStepA_ofNat zstep_arithStepA
  zsteps_arithReachA reaches_arithReachA)

section BootInModel

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
/-- **Concrete `Bootloader` Lift**: in ANY model `A ⊨ PA`, `recordMachine` reaches the coded
booted configuration `recordBootedZConfig` from `initZConfigA A`. -/
theorem recordMachine_boot_arithA :
    ArithReach A candidate (initZConfigA A) (ofNatA A (zConfigToNat bootFrame)) := by
  have hinit : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := 171))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair hPA]
    rfl
  rw [hinit]
  exact reaches_arithReachA hPA (by rw [ZConfig.init_toConfig]; exact ⟨7358, boot_exact⟩)

end BootInModel

end ArithBoot

section RecordSigma1

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem arithHaltsFrom_init_iff_sigma1Halts {N : ℕ} [NeZero N] (M : TM N) :
    ArithHaltsFrom A M (initZConfigA A) → (A ⊨ sigma1Halts M) := by
  rintro ⟨zₖ, ⟨k, a, b, h0, hsteps, hk⟩, hq⟩
  exact (realize_sigma1Halts hPA M).mpr ⟨k, a, b, zₖ, ⟨h0, hsteps, hk⟩, hq⟩

/-- The modified register program's internal halting entails the existence of an
internal history for the literal 171-state machine in the same model. -/
theorem zf171_haltingHistory_of_rmHalts
    (hrm : ArithRMHalts A logicalRegisterProgram (arithRecordCanonicalState A)) :
    ∃ k a b : A, IsHaltingHistoryA A candidate k a b := by
  have perm := (arithRMHalts_perm_iff hPA physicalRegister logicalRegister
    registerPermutation_left_inv registerPermutation_right_inv logicalRegisterProgram _).mpr hrm
  have physical : ArithRMHalts A physicalRegisterProgram (ArithRMState.ofNat A physicalCanonical) :=
    (arithRMHalts_congr_prog physicalRegisterProgram
      (fun pc => mapRMInstr physicalRegister (logicalRegisterProgram pc)) recordPermProg_eq _).mpr perm
  have inline := arithRMHalts_bypass_fwd hPA physicalRegisterProgram inlineRegisterProgram recordBypass_valid _
    physical
  have boot : ArithRMHalts A program (ArithRMState.ofNat A bootState) :=
    lift_boot_segments (Q := fun st => ArithRMHalts A program (ArithRMState.ofNat A st))
      (fun hc hy => arithRMHalts_of_rmStepsEq hPA hc hy) inline
  have sim := arith_haltsFrom_of_rmHalts hPA candidate hardware 169 program path liveRegisterSite []
    arithmetic_valid decoder_valid _ rfl (ofNatA A 0) boot
  have frame :=
    frameCodeA_ofNat hPA hardware path (-8) [] bootState 0
  rw [← frame] at sim
  rcases arithHaltsFrom_of_reach hPA (ArithBoot.recordMachine_boot_arithA hPA) sim with
    ⟨z, ⟨k, a, b, hz, hsteps, hend⟩, hhalt⟩
  exact ⟨k, a, b, z, ⟨hz, hsteps, hend⟩, hhalt⟩

theorem zf171_sigma1Halts_of_rmHalts
    (hrm : ArithRMHalts A logicalRegisterProgram (arithRecordCanonicalState A)) :
    A ⊨ sigma1Halts candidate :=
  (realize_sigma1Halts hPA candidate).mpr (zf171_haltingHistory_of_rmHalts hPA hrm)

end RecordSigma1

end ZfcIndependentTm.Sigma1
