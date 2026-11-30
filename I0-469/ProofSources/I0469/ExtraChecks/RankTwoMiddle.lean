module
public import I0469.ExtraSections

@[expose] public section
namespace PalomarI0469.ExtraChecks.RankTwoMiddle
open FormulaWords ExtraWords ExtraSections

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks rankTwoMiddle ((rank2.drop rankTwoSplit).take rankTwoSplit) := by checkFormulaBlocks

end PalomarI0469.ExtraChecks.RankTwoMiddle
