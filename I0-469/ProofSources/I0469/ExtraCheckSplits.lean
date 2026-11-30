module
public import I0469.ExtraSections

@[expose] public section
namespace PalomarI0469.ExtraSections
open NativeControl FormulaWords ExtraWords

/-! The longer address sections need smaller independent kernel checks.
The underlying word and the already checked boundaries are shared. -/

def rankTwoLastBlocks : List Block := ((rank2.drop rankTwoSplit).drop rankTwoSplit).take rankTwoSplit
def rankTwoLateSplit : Nat := 17
def rankTwoLate : Site := finish rankTwoLast (rankTwoLastBlocks.take rankTwoLateSplit)
def rankThreeMiddleBlocks : List Block := (rank3.drop rankThreeSplit).take rankThreeSplit
def rankThreeMiddleCut : Nat := 18
def rankThreeMiddleTail : Site := finish rankThreeMiddle (rankThreeMiddleBlocks.take rankThreeMiddleCut)
def rankThreeEndBlocks : List Block := ((rank3.drop rankThreeSplit).drop rankThreeSplit).drop rankThreeSplit
def rankThreeEndCut : Nat := 16
def rankThreeEndTail : Site := finish rankThreeEnd (rankThreeEndBlocks.take rankThreeEndCut)
def rankFiveBlocks : List Block := rank5
def rankFiveCut : Nat := 15
def rankFiveTail : Site := finish rankBoundary₄ (rankFiveBlocks.take rankFiveCut)
def rankSixFirstBlocks : List Block := rank6.take rankSixSplit
def rankSixFirstCut : Nat := 14
def rankSixFirstTail : Site := finish rankBoundary₅ (rankSixFirstBlocks.take rankSixFirstCut)
def rankSixMiddleBlocks : List Block := (rank6.drop rankSixSplit).take rankSixSplit
def rankSixMiddleCut : Nat := 14
def rankSixMiddleTail : Site := finish rankSixMiddle (rankSixMiddleBlocks.take rankSixMiddleCut)
def rankSixLastBlocks : List Block := (rank6.drop rankSixSplit).drop rankSixSplit
def rankSixLastCut : Nat := 13
def rankSixLastTail : Site := finish rankSixLast (rankSixLastBlocks.take rankSixLastCut)

end PalomarI0469.ExtraSections
