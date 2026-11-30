module
public import I0469.ExtraSections

@[expose] public section
namespace PalomarI0469.ExtraChecks.ChoiceFirst
open FormulaWords ExtraWords ExtraSections

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem prefix_checked : Checks firstLiteral choicePrefix := by checkFormulaBlocks
theorem checked : Checks firstEvaluation (choiceTail.take choiceSplit) := by checkFormulaBlocks

end PalomarI0469.ExtraChecks.ChoiceFirst
