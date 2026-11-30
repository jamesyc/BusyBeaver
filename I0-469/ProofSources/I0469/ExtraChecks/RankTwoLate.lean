module
public import I0469.ExtraCheckSplits

@[expose] public section
namespace PalomarI0469.ExtraChecks.RankTwoLate
open FormulaWords ExtraWords ExtraSections

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks rankTwoLate (rankTwoLastBlocks.drop rankTwoLateSplit) := by checkFormulaBlocks

end PalomarI0469.ExtraChecks.RankTwoLate
