module
public import I0469.ArithmeticFormulaMacros
public import I0469.ArithmeticCompare
public import I0469.NativeAX

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor_zero writeUnpaired)
open I0451.Runtime (putRegister)
open NativeControl (Site bits atSite)
open NativeDispatch (Handler)
open NativeReader (Reader)
open NativeAX (axEntry pushEntry splitStem transferHead bodyStart bodyWords header)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def axPushed (r : Fin 9 → V) : Fin 9 → V :=
  savedRegisters (emittedRegisters 3 (readRegisters .axiomInput (formulaRun header r)))

noncomputable def axPrepared (r : Fin 9 → V) : Fin 9 → V :=
  let saved := axPushed r
  let raw := writeUnpaired (putRegister saved 8 0) (saved 8)
  transferRegisters 6 1 (transferRegisters 7 8 raw)

noncomputable def axFinish (r : Fin 9 → V) : Fin 9 → V :=
  let tested := discardRegisters 5 6 (duplicateRegisters 3 6 7 r)
  discardRegisters 5 6 (transferRegisters 4 5 (transferRegisters 7 6 tested))

noncomputable def axRegisters (r : Fin 9 → V) : Fin 9 → V :=
  axFinish (formulaRun (FormulaWords.operations bodyWords) (axPrepared r))

private theorem ax_setup {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve Handler.ax.site r) (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve bodyStart (axPrepared r) := by
  have entry : AtRegisters start reserve axEntry r := ModelAt.relabel h (by decide +kernel) (by decide)
  have headerRoute : FormulaMacros.resolve header axEntry = some Reader.axiomInput.entry := by decide +kernel
  have readAt := (formula_path headerRoute (by decide +kernel)).2 start reserve r entry nonempty first second
  have clean := formulaRun_preserves_scratch header r
  let read := readRegisters .axiomInput (formulaRun header r)
  have loaded : AtRegisters start reserve Reader.axiomInput.exit read := readAt.read .axiomInput nonempty
    (clean.1.trans first) (clean.2.trans second)
  have left : read 6 = 0 := by simpa [read, readRegisters, Reader.source, Reader.destination, putRegister] using clean.1.trans first
  have right : read 7 = 0 := by simpa [read, readRegisters, Reader.source, Reader.destination, putRegister] using clean.2.trans second
  have parameter : FormulaMacros.resolve [.param 0] Reader.axiomInput.exit = some pushEntry := by decide +kernel
  let emitted := emittedRegisters 3 read
  have atPush : AtRegisters start reserve pushEntry emitted :=
    (formula_path parameter (by decide)).2 start reserve read loaded nonempty left right
  have push : NativeStack.Push pushEntry (atSite splitStem "000") := NativeResolver.push_sound (by decide +kernel)
  have emit6 : emitted 6 = 0 := by simpa [emitted, emittedRegisters, savedRegisters, putRegister] using left
  have emit7 : emitted 7 = 0 := by simpa [emitted, emittedRegisters, savedRegisters, putRegister] using right
  have pushed : AtRegisters start reserve (atSite splitStem "000") (axPushed r) :=
    atPush.push push nonempty emit6 emit7 (by decide)
  have split : NativeReader.Split splitStem 8 := NativeReader.Split.ofCheck (by decide +kernel)
  have stack6 : axPushed r 6 = 0 := by simpa [axPushed, emitted, savedRegisters, putRegister] using emit6
  have stack7 : axPushed r 7 = 0 := by simpa [axPushed, emitted, savedRegisters, putRegister] using emit7
  have restore : NativeControl.Transfer (atSite splitStem "010") transferHead 7 8 := NativeResolver.transfer_sound (by decide +kernel)
  have take : NativeControl.Transfer transferHead bodyStart 6 1 := NativeResolver.transfer_sound (by decide +kernel)
  have gave := pushed.unpair split (by decide) (by decide) nonempty (transfer_entry_fits restore)
  rw [stack6, stack7, cantor_zero, zero_add] at gave
  exact (gave.transfer restore (by decide) nonempty (transfer_entry_fits take)).transfer take (by decide) nonempty (by decide +kernel)

private def tailSite (ones zeros : Nat) : Site :=
  bits "111010010010010" ++ List.replicate ones true ++ List.replicate zeros false

private theorem ax_finish {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (FormulaWords.finish bodyStart bodyWords) r) (nonempty : reserve ≠ []) :
    AtRegisters start reserve (Seed.site .fresh) (axFinish r) := by
  let first := tailSite 71 4
  let scratch := tailSite 72 2
  let operand := tailSite 73 2
  let second := tailSite 74 3
  have copy : NativeControl.Duplicate (FormulaWords.finish bodyStart bodyWords) first 3 6 7 :=
    NativeResolver.duplicate_sound (by decide +kernel)
  have firstGuard : NativeControl.discardEnd first 5 6 = some scratch := by decide +kernel
  have scratchMove : NativeControl.Transfer scratch operand 7 6 := NativeResolver.transfer_sound (by decide +kernel)
  have operandMove : NativeControl.Transfer operand second 4 5 := NativeResolver.transfer_sound (by decide +kernel)
  have secondGuard : NativeControl.discardEnd second 5 6 = some (bits "111010010010011") := by decide +kernel
  have copied := h.duplicate copy (by decide) (by decide) (by decide) nonempty (by decide)
  have tested := copied.discard firstGuard (by decide) nonempty (by decide)
  have moved := tested.transfer scratchMove (by decide) nonempty (by decide)
  have shifted := moved.transfer operandMove (by decide) nonempty (by decide)
  exact (shifted.discard secondGuard (by decide) nonempty (by decide)).return_ax

/-- The literal AX path includes the header, both reads, checked formula
emitter, and both freshness guards in an arbitrary arithmetic model. -/
theorem AtRegisters.ax {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve Handler.ax.site r) (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve (Seed.site .fresh) (axRegisters r) := by
  have prepared := ax_setup h nonempty first second
  have check : FormulaWords.Checks bodyStart bodyWords := FormulaWords.checks_append AXCheckFirst.checked AXCheckLast.checked
  have left : axPrepared r 6 = 0 := by simp [axPrepared, transferRegisters, putRegister]
  have right : axPrepared r 7 = 0 := by simp [axPrepared, transferRegisters, putRegister]
  have constructed := (formula_replay check (by decide +kernel)).2 start reserve (axPrepared r) prepared nonempty left right
  exact ax_finish constructed nonempty

end PalomarI0469.ArithmeticMachine
