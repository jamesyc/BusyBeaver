module
public import I0469.ExtraChecks.ChoiceFirst
public import I0469.ExtraChecks.ChoiceLast

@[expose] public section
namespace PalomarI0469.ExtraChoiceCheck
open FormulaWords ExtraWords ExtraSections

theorem prefix_checked : Checks firstLiteral choicePrefix := ExtraChecks.ChoiceFirst.prefix_checked

theorem tail_checked : Checks firstEvaluation choiceTail :=
  checks_split (blocks := choiceTail) (atIndex := choiceSplit)
    ExtraChecks.ChoiceFirst.checked ExtraChecks.ChoiceLast.checked

end PalomarI0469.ExtraChoiceCheck
