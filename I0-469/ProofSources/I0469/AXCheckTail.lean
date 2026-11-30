module
public import I0469.AXWords

@[expose] public section
namespace PalomarI0469.AXCheckTail
open FormulaWords AXWords

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks tailMiddle (body2.drop tailSplit) := by checkFormulaBlocks

end PalomarI0469.AXCheckTail
