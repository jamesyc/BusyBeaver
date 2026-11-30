module
public import I0469.ExtraCheckSplits

@[expose] public section
namespace PalomarI0469.ExtraChecks.RankThreeMiddleTail
open FormulaWords ExtraWords ExtraSections

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem checked : Checks rankThreeMiddleTail (rankThreeMiddleBlocks.drop rankThreeMiddleCut) := by checkFormulaBlocks

end PalomarI0469.ExtraChecks.RankThreeMiddleTail
