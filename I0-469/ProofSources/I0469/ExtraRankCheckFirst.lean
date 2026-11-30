module
public import I0469.ExtraChecks.RankOne
public import I0469.ExtraChecks.RankTwoFirst
public import I0469.ExtraChecks.RankTwoMiddle
public import I0469.ExtraChecks.RankTwoLast
public import I0469.ExtraChecks.RankTwoLate
public import I0469.ExtraChecks.RankTwoEnd
public import I0469.ExtraChecks.RankThreeFirst
public import I0469.ExtraChecks.RankThreeMiddle
public import I0469.ExtraChecks.RankThreeMiddleTail
public import I0469.ExtraChecks.RankThreeLast
public import I0469.ExtraChecks.RankThreeEnd
public import I0469.ExtraChecks.RankThreeEndTail

@[expose] public section
namespace PalomarI0469.ExtraRankCheckFirst
open FormulaWords ExtraWords ExtraSections

theorem checked₁ : Checks choiceBoundary rank1 := ExtraChecks.RankOne.checked

theorem checked₂ : Checks rankBoundary₁ rank2 :=
  checks_split (blocks := rank2) (atIndex := rankTwoSplit) ExtraChecks.RankTwoFirst.checked
    (checks_split (blocks := rank2.drop rankTwoSplit) (atIndex := rankTwoSplit)
      ExtraChecks.RankTwoMiddle.checked
      (checks_split (blocks := (rank2.drop rankTwoSplit).drop rankTwoSplit) (atIndex := rankTwoSplit)
        (checks_split (blocks := rankTwoLastBlocks) (atIndex := rankTwoLateSplit)
          ExtraChecks.RankTwoLast.checked ExtraChecks.RankTwoLate.checked) ExtraChecks.RankTwoEnd.checked))

theorem checked₃ : Checks rankBoundary₂ rank3 :=
  checks_split (blocks := rank3) (atIndex := rankThreeSplit) ExtraChecks.RankThreeFirst.checked
    (checks_split (blocks := rank3.drop rankThreeSplit) (atIndex := rankThreeSplit)
      (checks_split (blocks := rankThreeMiddleBlocks) (atIndex := rankThreeMiddleCut)
        ExtraChecks.RankThreeMiddle.checked ExtraChecks.RankThreeMiddleTail.checked)
      (checks_split (blocks := (rank3.drop rankThreeSplit).drop rankThreeSplit) (atIndex := rankThreeSplit)
        ExtraChecks.RankThreeLast.checked (checks_split (blocks := rankThreeEndBlocks) (atIndex := rankThreeEndCut)
        ExtraChecks.RankThreeEnd.checked ExtraChecks.RankThreeEndTail.checked)))

end PalomarI0469.ExtraRankCheckFirst
