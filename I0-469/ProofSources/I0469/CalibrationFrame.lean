module
public import I0469.Bootstrap
public import I0469.Bootstrap.CalibrationFrameData
public import I0469.PreparedIncrement

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

set_option maxRecDepth 10000

/-- The exact million-step checkpoint is a clean marked register frame. -/
theorem calibrated_layout :
    pack (registerFrame calibratedWord calibratedGap calibratedBank) = calibrationExit := by
  decide +kernel

theorem calibrated_headroom :
    calibratedWord.length + calibratedGap = 131 ∧ calibratedBank.length = 201 ∧
      calibratedBank.drop 192 = [0, 0, 0, 0, 1, 0, 0, 0, 3] := by
  decide +kernel

theorem calibrated_first_instruction :
    Path canonicalDecoder canonicalRank root calibratedWord (issueControl .dec 0) := by
  refine .branch (next := 8) (by decide +kernel) (by decide +kernel) ?_
  refine .branch (next := 11) (by decide +kernel) (by decide +kernel) ?_
  refine .branch (next := 16) (by decide +kernel) (by decide +kernel) ?_
  exact .exit (write := false) (right := true) (by decide +kernel) (by decide +kernel)

theorem literal_reaches_calibrated :
    Reach1 machine blank (registerFrame calibratedWord calibratedGap calibratedBank) := by
  let target := registerFrame calibratedWord calibratedGap calibratedBank
  have packed : packedRun machine 1005660 (pack blank) = some (pack target) := by
    rw [calibrated_layout]
    exact packed_calibration_exact
  have unpacked : run machine 1005660 blank = some target := run_of_packed_zc packed
  exact ⟨1005659, unpacked⟩

end PalomarI0469.Runtime
