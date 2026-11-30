module
public import I0469.ExtraProgram
public import I0469.ExtraChoiceCheck
public import I0469.ExtraRankCheckFirst
public import I0469.ExtraRankCheckLast
public import I0469.NativeDispatch

@[expose] public section
namespace PalomarI0469.NativeExtra
open NativeControl NativeDispatch FormulaMacros FormulaWords PalomarI0469.Runtime

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private def drainOperand : Site := bits "1110100100101000"
private def drainCache : Site := bits "1110100100101010"
private def firstLiteral : Site := ExtraWords.firstLiteral

/-- EXTRA clears the stale parameters and begins emitting the closed-domain
choice word. The exact prefix ends at the first evaluation macro. -/
theorem first_prefix {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve Handler.extra.site r firstEvaluation
      (FormulaMacros.run beforeFirstEvaluation (write (write r 4 0) 5 0)) := by
  have left : Drain drainOperand drainCache 4 := NativeResolver.drain_sound (by decide +kernel)
  have right : Drain drainCache firstLiteral 5 := NativeResolver.drain_sound (by decide +kernel)
  let cleared := write (write r 4 0) 5 0
  have clean₁ : cleared 6 = 0 := by simpa [cleared] using first
  have clean₂ : cleared 7 = 0 := by simpa [cleared] using second
  have path := (left.run nonempty r).trans ((right.run nonempty (write r 4 0)).trans
    (replay ExtraChoiceCheck.prefix_checked nonempty cleared clean₁ clean₂))
  have start : tapeCode Handler.extra.site = tapeCode drainOperand := by decide +kernel
  intro s input
  exact path s ⟨input.1.trans start, input.2⟩

private theorem rank_checked : Checks choiceBoundary rankBlocks :=
  checks_append ExtraRankCheckFirst.checked₁ (checks_append ExtraRankCheckFirst.checked₂
    (checks_append ExtraRankCheckFirst.checked₃ (checks_append ExtraRankCheckLast.checked₄
      (checks_append ExtraRankCheckLast.checked₅ ExtraRankCheckLast.checked₆))))

/-- EXTRA emits both archived words in order and returns to the next
command boundary. The register result uses the abstract macro semantics. -/
theorem run {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve Handler.extra.site r (Seed.site .fresh) (evaluate r) := by
  let cleared := write (write r 4 0) 5 0
  have good₁ : cleared 6 = 0 := by simpa [cleared] using first
  have good₂ : cleared 7 = 0 := by simpa [cleared] using second
  let mid := FormulaMacros.run beforeFirstEvaluation cleared
  have midScratch := run_keeps_scratch beforeFirstEvaluation cleared
  have choice := (first_prefix nonempty r first second).trans
    (replay ExtraChoiceCheck.tail_checked nonempty mid (midScratch.1.trans good₁) (midScratch.2.trans good₂))
  have choicePath : Advances reserve Handler.extra.site r choiceBoundary (FormulaMacros.run choiceProgram cleared) := by
    simpa only [choiceProgram, FormulaMacros.run_append, choiceBoundary, ExtraWords.choiceBoundary,
      firstEvaluation, mid] using choice
  have ready := run_keeps_scratch choiceProgram cleared
  have rankPath := replay rank_checked nonempty (FormulaMacros.run choiceProgram cleared)
    (ready.1.trans good₁) (ready.2.trans good₂)
  exact choicePath.trans (rankPath.trans (return_extra reserve _))

end PalomarI0469.NativeExtra
