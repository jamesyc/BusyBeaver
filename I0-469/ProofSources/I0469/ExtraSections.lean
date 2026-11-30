module
public import I0469.ExtraWords

@[expose] public section
namespace PalomarI0469.ExtraSections
open NativeControl FormulaWords ExtraWords

/-! Only the checking boundaries change here. The actual macro words
and their decoder addresses remain in `ExtraWords`. -/

def choiceSplit : Nat := 48
def rankTwoSplit : Nat := 34
def rankThreeSplit : Nat := 35
def rankSixSplit : Nat := 27

def choiceMiddle : Site := finish firstEvaluation (choiceTail.take choiceSplit)

def rankTwoMiddle : Site := finish rankBoundary₁ (rank2.take rankTwoSplit)
def rankTwoLast : Site := finish rankTwoMiddle ((rank2.drop rankTwoSplit).take rankTwoSplit)
def rankTwoEnd : Site := finish rankTwoLast (((rank2.drop rankTwoSplit).drop rankTwoSplit).take rankTwoSplit)

def rankThreeMiddle : Site := finish rankBoundary₂ (rank3.take rankThreeSplit)
def rankThreeLast : Site := finish rankThreeMiddle ((rank3.drop rankThreeSplit).take rankThreeSplit)
def rankThreeEnd : Site := finish rankThreeLast (((rank3.drop rankThreeSplit).drop rankThreeSplit).take rankThreeSplit)

def rankSixMiddle : Site := finish rankBoundary₅ (rank6.take rankSixSplit)
def rankSixLast : Site := finish rankSixMiddle ((rank6.drop rankSixSplit).take rankSixSplit)

end PalomarI0469.ExtraSections
