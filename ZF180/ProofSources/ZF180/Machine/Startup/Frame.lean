module
public import ZF180.Machine.Startup
public import ZF180.Machine.FrameLayout
public import ZF180.Machine.Startup.Initial

@[expose] public section
namespace M180.Startup
open BinaryTape M180.Calibration

set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

/-- The padding outside the fixed 45-cell program window. -/
def startupPadding : Nat := 111

/-- The finite right exterior, beginning nine cells beyond the startup head. -/
def rightTail : List Bool := [true, false, false, false, true, false, false, true, true, true, true, true, true]

theorem final_exact : unpack checkpoint8 = frameN sourceStart.pc sourceStart.registers startupPadding rightTail := by
  decide +kernel

theorem blank_to_frame :
    Reach literal (zc 0 [] []) (frameN sourceStart.pc sourceStart.registers startupPadding rightTail) :=
  ⟨62736, by simpa only [final_exact] using startup_exact⟩

end M180.Startup
