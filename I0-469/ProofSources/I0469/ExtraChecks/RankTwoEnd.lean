module
public import I0469.ExtraSections

@[expose] public section
namespace PalomarI0469.ExtraChecks.RankTwoEnd
open FormulaWords ExtraWords ExtraSections

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks rankTwoEnd (((rank2.drop rankTwoSplit).drop rankTwoSplit).drop rankTwoSplit) := by checkFormulaBlocks

end PalomarI0469.ExtraChecks.RankTwoEnd
