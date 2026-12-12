module

public import ZF171.Interop.RegisterMachine.Tape.Decoder
public import TuringCryptids.RegisterMachine
public import ZF171.Verification.Boot
public import ZF171.Verification.Sites0
public import ZF171.Verification.Sites1
public import ZF171.Verification.Sites2
public import ZF171.Verification.Sites3
public import ZF171.Verification.Sites4
public import ZF171.Verification.Sites5
public import ZF171.Verification.Sites6
public import ZF171.Verification.Sites7

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData
open ZF171.Interop.RegisterMachine.Tape

open ZfcIndependentTm ZfcIndependentTm.VMCorrectness Turing.Verification

private theorem native_decoder_valid (pc : Fin registerProgramSize) :
    (hardware.decoderChecks candidate 169 path).checkLiveSite
      nativeInlineRegisterProgram liveRegisterSite pc = true := by
  have all : Interval siteCheck 0 registerProgramSize :=
    (((interval0.join interval1).join (interval2.join interval3)).join
      ((interval4.join interval5).join (interval6.join interval7))).join intervalTail
  simpa only [siteCheck, pc.isLt, ↓reduceDIte, Fin.eta] using
    all pc.val (Nat.zero_le _) pc.isLt

private theorem program_eq : TuringCryptids.RegisterMachine.program program = nativeInlineRegisterProgram :=
  TuringCryptids.RegisterMachine.program_encodeProgram _

theorem decoder_valid (pc : Fin registerProgramSize) :
    hardware.checkLiveSite candidate 169 program path liveRegisterSite pc = true := by
  rw [LeftShiftArithHW.checkLiveSite_eq_native, program_eq]
  exact native_decoder_valid pc

/-- The literal machine realizes the native register program from its verified startup frame. -/
theorem halts_iff_turing_register_program :
    candidate.Halts ↔ Turing.PartialRun.Halts (Turing.RegisterMachine.step (TuringCryptids.RegisterMachine.program program))
      (TuringCryptids.RegisterMachine.state bootState) := by
  have h : candidate.Reaches Config.init bootFrame.toConfig := ⟨7358, boot_exact⟩
  rw [TM.halts_iff_haltsFrom_of_reaches h, program_eq]
  exact LeftShiftArithHW.haltsFrom_iff_halts_live candidate hardware
    169 nativeInlineRegisterProgram path liveRegisterSite (-8) [] arithmetic_valid native_decoder_valid
    (TuringCryptids.RegisterMachine.state bootState) rfl 0

/-- The legacy register view has the same halting behavior. -/
theorem halts_iff_register_program : candidate.Halts ↔ RMHalts program bootState :=
  halts_iff_turing_register_program.trans
    (TuringCryptids.RegisterMachine.halts_iff program bootState).symm

end ZF171.Verification
