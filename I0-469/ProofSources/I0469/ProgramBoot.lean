module
public import I0469.CalibrationFrame
public import I0469.RegisterProgram
public import I0469.StateMerge

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape

def calibratedProgram : ProgramState := ⟨calibratedWord, calibratedBank⟩

/-- Halting after calibration is equivalent to a finite history of
the normalized register program. -/
theorem calibrated_frame_halts_iff_program :
    Halts machine (registerFrame calibratedWord calibratedGap calibratedBank) ↔
      ProgramHalts calibratedProgram := by
  have frame : calibratedProgram.frame 131 =
      registerFrame calibratedWord calibratedGap calibratedBank := by decide +kernel
  rw [← frame]
  have merge : Halts machine (calibratedProgram.frame 131) ↔
      Halts unmerged (calibratedProgram.frame 131) :=
    halts_from_root_iff_unmerged _ _
  have normal : NormalAddress calibratedProgram.address :=
    canonical_path_address calibrated_first_instruction
  have bank : 10 ≤ calibratedProgram.bank.length := by decide +kernel
  have fits : calibratedProgram.address.length ≤ 131 := by decide +kernel
  exact merge.trans (program_halts_iff_unmerged normal bank (by decide) fits).symm

/-- Blank-tape halting of the exact literal is equivalent to a finite
register-program history from the calibrated state. -/
theorem literal_halts_iff_program : Halts machine blank ↔ ProgramHalts calibratedProgram :=
  (halts_after_reach literal_reaches_calibrated.reach).trans calibrated_frame_halts_iff_program

end PalomarI0469.Runtime
