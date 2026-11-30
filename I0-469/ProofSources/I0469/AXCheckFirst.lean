module
public import I0469.AXWords

@[expose] public section
namespace PalomarI0469.AXCheckFirst
open FormulaWords

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks AXWords.start AXWords.body1 := by checkFormulaBlocks

end PalomarI0469.AXCheckFirst
