module
public import I0469.AXCheckFirst
public import I0469.AXCheckLast
public import I0469.NativeCompare
public import I0469.NativeDispatch

@[expose] public section
namespace PalomarI0469.NativeAX
open NativeControl NativeDispatch NativeReader NativeResolver NativeStack FormulaWords
open PalomarI0469.Runtime

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def header : List FormulaMacros.Macro := [.param 1, .param 2, .combine 2]

def axEntry : Site := bits "111010010010010000000"
def pushEntry : Site := bits "111010010010010111000"
def splitStem : Site := bits "1110100100100101111"
def transferHead : Site := bits "1110100100100101111100"
def bodyStart : Site := AXWords.start
def bodyWords : List Block := AXWords.body1 ++ AXWords.body2

def afterHeader (r : Registers) : Registers := FormulaMacros.run header r
def afterRead (r : Registers) : Registers := readResult .axiomInput (afterHeader r)
def firstFormula (r : Registers) : Registers := emitted 3 (afterRead r)
def gathered (r : Registers) : Registers := transfer 7 8 (unpaired 8 (saved (firstFormula r)))
def prepared (r : Registers) : Registers := transfer 6 1 (gathered r)
def constructed (r : Registers) : Registers := FormulaMacros.run (operations bodyWords) (prepared r)

private theorem header_checked : FormulaMacros.resolve header axEntry = some Reader.axiomInput.entry := by decide +kernel
private theorem parameter_checked :
    FormulaMacros.Macro.resolve (.param 0) Reader.axiomInput.exit = some pushEntry := by decide +kernel
private theorem split_checked : Split splitStem 8 := Split.ofCheck (by decide +kernel)

private theorem setup {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) : Advances reserve Handler.ax.site r bodyStart (prepared r) := by
  have headerPath := FormulaMacros.run_resolves header_checked nonempty r first second
  have clean := FormulaMacros.run_keeps_scratch header r
  have readPath := NativeReader.read nonempty .axiomInput (afterHeader r)
    (clean.1.trans first) (clean.2.trans second)
  have read₁ : afterRead r 6 = 0 := by
    simpa [afterRead, afterHeader, readResult, Reader.source, Reader.destination] using clean.1.trans first
  have read₂ : afterRead r 7 = 0 := by
    simpa [afterRead, afterHeader, readResult, Reader.source, Reader.destination] using clean.2.trans second
  have parameter := FormulaMacros.Macro.resolve_sound parameter_checked nonempty (afterRead r) read₁ read₂
  have emit₁ : firstFormula r 6 = 0 := by simpa [firstFormula, emitted, saved] using read₁
  have emit₂ : firstFormula r 7 = 0 := by simpa [firstFormula, emitted, saved] using read₂
  have pushCode : pushEnd pushEntry = some (atSite splitStem "000") := by decide +kernel
  have save := (push_sound pushCode).run nonempty (firstFormula r) emit₁ emit₂
  have split := split_checked.run (by decide) (by decide) nonempty (saved (firstFormula r))
  have restCode : transferEnd (atSite splitStem "010") 7 8 = some transferHead := by decide +kernel
  have restore := (transfer_sound restCode).run (by decide) nonempty (unpaired 8 (saved (firstFormula r)))
  have headerCode : transferEnd transferHead 6 1 = some bodyStart := by decide +kernel
  have addHead := (transfer_sound headerCode).run (by decide) nonempty (gathered r)
  have whole := headerPath.trans (readPath.trans (parameter.trans
    (save.trans (split.trans (restore.trans addHead)))))
  have entry : tapeCode Handler.ax.site = tapeCode axEntry := by decide +kernel
  intro s h
  exact whole s ⟨h.1.trans entry, h.2⟩

private def tailSite (ones zeros : Nat) : Site :=
  bits "111010010010010" ++ List.replicate ones true ++ List.replicate zeros false

private def firstComparison : Site := tailSite 71 4
private def moveScratch : Site := tailSite 72 2
private def moveOperand : Site := tailSite 73 2
private def secondComparison : Site := tailSite 74 3

def finishAxiom (r : Registers) : Registers :=
  let split := duplicate 3 6 7 r
  let tested := discardIfEqual 5 6 split
  let restored := transfer 7 6 tested
  let reloaded := transfer 4 5 restored
  discardIfEqual 5 6 reloaded

def evaluate (r : Registers) : Registers := finishAxiom (constructed r)

theorem finish_clears (r : Registers) : finishAxiom r 3 = 0 ∧ finishAxiom r 6 = 0 ∧ finishAxiom r 7 = 0 := by
  simp [finishAxiom, clearPair, transfer, duplicate, write]

private theorem epilogue {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve (finish bodyStart bodyWords) r (Seed.site .fresh) (finishAxiom r) := by
  have copy : duplicateEnd (finish bodyStart bodyWords) 3 6 7 = some firstComparison := by decide +kernel
  have guard₁ : discardEnd firstComparison 5 6 = some moveScratch := by decide +kernel
  have move₁ : transferEnd moveScratch 7 6 = some moveOperand := by decide +kernel
  have move₂ : transferEnd moveOperand 4 5 = some secondComparison := by decide +kernel
  have guard₂ : discardEnd secondComparison 5 6 = some (bits "111010010010011") := by decide +kernel
  refine ((duplicate_sound copy).run (by decide) (by decide) (by decide) nonempty r).trans ?_
  refine (discard_sound guard₁ (by decide) nonempty _).trans ?_
  refine ((transfer_sound move₁).run (by decide) nonempty _).trans ?_
  refine ((transfer_sound move₂).run (by decide) nonempty _).trans ?_
  exact (discard_sound guard₂ (by decide) nonempty _).trans (return_ax reserve _)

/-- AX's complete continuation, including the additive operand read and
both freshness checks. -/
theorem run {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve Handler.ax.site r (Seed.site .fresh) (evaluate r) := by
  have ready₁ : prepared r 6 = 0 := by simp [prepared, transfer]
  have ready₂ : prepared r 7 = 0 := by simp [prepared, gathered, transfer]
  have built := replay (checks_append AXCheckFirst.checked AXCheckLast.checked) nonempty (prepared r) ready₁ ready₂
  exact (setup nonempty r first second).trans (built.trans (epilogue nonempty (constructed r)))

end PalomarI0469.NativeAX
