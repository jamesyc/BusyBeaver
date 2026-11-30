module
public import I0469.ExtraCheckSplits

@[expose] public section
namespace PalomarI0469.ExtraChecks.RankSixMiddleTail
open FormulaWords ExtraWords ExtraSections

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks rankSixMiddleTail (rankSixMiddleBlocks.drop rankSixMiddleCut) := by checkFormulaBlocks

end PalomarI0469.ExtraChecks.RankSixMiddleTail
