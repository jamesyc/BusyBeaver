module
public import ZF186.Machine.Startup
public import ZF186.Machine.FrameLayout
public import ZF186.Machine.Startup.Initial

@[expose] public section
namespace M186.Startup
open BinaryTape M186.Calibration

set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

/-- The padding outside the fixed 38-cell program window. -/
def startupPadding : Nat := 158

/-- The blank exterior to the right of the window. -/
def rightTail : List Bool := []

theorem final_exact : unpack checkpoint11 = frameN sourceStart.pc sourceStart.registers startupPadding rightTail := by
  decide +kernel

theorem blank_to_frame :
    Reach literal (zc 0 [] []) (frameN sourceStart.pc sourceStart.registers startupPadding rightTail) :=
  ⟨86524, by simpa only [final_exact] using startup_exact⟩

end M186.Startup
