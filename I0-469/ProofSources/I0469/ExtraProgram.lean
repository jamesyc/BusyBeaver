module
public import I0469.ExtraWords

@[expose] public section
namespace PalomarI0469.NativeExtra
open NativeControl FormulaMacros FormulaWords

/-- The archive's closed-choice word through the variable immediately
preceding its first evaluation macro. -/
def beforeFirstEvaluation : List Macro := operations ExtraWords.choicePrefix

def firstEvaluation : Site := ExtraWords.firstEvaluation

def choiceBoundary : Site := ExtraWords.choiceBoundary

def rankBlocks : List Block :=
  ExtraWords.rank1 ++ (ExtraWords.rank2 ++ (ExtraWords.rank3 ++
    (ExtraWords.rank4 ++ (ExtraWords.rank5 ++ ExtraWords.rank6))))

def choiceProgram : List Macro := beforeFirstEvaluation ++ operations ExtraWords.choiceTail
def rankProgram : List Macro := operations rankBlocks

def evaluate (r : Registers) : Registers :=
  let cleared := write (write r 4 0) 5 0
  FormulaMacros.run rankProgram (FormulaMacros.run choiceProgram cleared)

end PalomarI0469.NativeExtra
