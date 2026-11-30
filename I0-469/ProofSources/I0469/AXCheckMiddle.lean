module
public import I0469.AXWords

@[expose] public section
namespace PalomarI0469.AXCheckMiddle
open FormulaWords AXWords

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks middle (body2.take tailSplit) := by checkFormulaBlocks

end PalomarI0469.AXCheckMiddle
