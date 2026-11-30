module
public import I0469.Bootstrap.CalibrationFrameData
public import I0469.ProgramInterpreter

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape

/-- The program begins at the zero address, with all nine live counters zero. -/
def nativeInitial : ProgramState := ⟨[], initialBank⟩

def nativeAtCalibration : ProgramState := ⟨[false, true], calibratedBank⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 64000000

theorem native_loader_layout :
    pack (registerFrame [] initialGap initialBank) = loaderExit ∧
      initialBank.drop 192 = List.replicate 9 0 ∧ initialBank.length = 201 := by
  decide +kernel

/-- The archive's abstract warm-up is replayed in the certified interpreter. -/
theorem native_startup_run : runProgram 173 nativeInitial = some nativeAtCalibration := by
  decide +kernel

end PalomarI0469.Runtime
