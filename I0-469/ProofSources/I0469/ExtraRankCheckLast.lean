module
public import I0469.ExtraChecks.RankFour
public import I0469.ExtraChecks.RankFive
public import I0469.ExtraChecks.RankFiveTail
public import I0469.ExtraChecks.RankSixFirst
public import I0469.ExtraChecks.RankSixFirstTail
public import I0469.ExtraChecks.RankSixMiddle
public import I0469.ExtraChecks.RankSixMiddleTail
public import I0469.ExtraChecks.RankSixLast
public import I0469.ExtraChecks.RankSixLastTail

@[expose] public section
namespace PalomarI0469.ExtraRankCheckLast
open FormulaWords ExtraWords ExtraSections

theorem checked₄ : Checks rankBoundary₃ rank4 := ExtraChecks.RankFour.checked

theorem checked₅ : Checks rankBoundary₄ rank5 := (checks_split (blocks := rankFiveBlocks) (atIndex := rankFiveCut)
      ExtraChecks.RankFive.checked ExtraChecks.RankFiveTail.checked)

theorem checked₆ : Checks rankBoundary₅ rank6 :=
  checks_split (blocks := rank6) (atIndex := rankSixSplit)
    (checks_split (blocks := rankSixFirstBlocks) (atIndex := rankSixFirstCut)
      ExtraChecks.RankSixFirst.checked ExtraChecks.RankSixFirstTail.checked)
    (checks_split (blocks := rank6.drop rankSixSplit) (atIndex := rankSixSplit)
      (checks_split (blocks := rankSixMiddleBlocks) (atIndex := rankSixMiddleCut)
      ExtraChecks.RankSixMiddle.checked ExtraChecks.RankSixMiddleTail.checked) (checks_split (blocks := rankSixLastBlocks) (atIndex := rankSixLastCut)
      ExtraChecks.RankSixLast.checked ExtraChecks.RankSixLastTail.checked))

end PalomarI0469.ExtraRankCheckLast
