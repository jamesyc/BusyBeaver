module
public import I0469.ArithmeticSymbolic
public import I0469.NativeExtra

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor)
open I0451.Runtime (putRegister)
open NativeControl (bits)
open NativeDispatch (Handler)
open ExtraOutput (afterChoice afterRank choiceCode rankCode)
open ArithmeticDerivation.ArithmeticValue (modelEval eval_closed)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def storeFormula (r : Fin 9 → V) (word : V) : Fin 9 → V :=
  putRegister (putRegister r 2 (cantor (r 1) (r 2))) 1 word

noncomputable def extraRegisters (r : Fin 9 → V) : Fin 9 → V :=
  storeFormula (storeFormula (putRegister (putRegister r 4 0) 5 0) (choiceCode : V)) (rankCode : V)

private theorem next_formula (s : SymbolicFormula.Bank) (word : SymbolicFormula.Value) (r : Fin 9 → V) :
    modelValues (ExtraOutput.nextWord s word) r = storeFormula (modelValues s r) (modelEval r word) := by
  simp only [ExtraOutput.nextWord, modelValues_put, modelEval, storeFormula] <;> rfl

private theorem extra_symbolic (r : Fin 9 → V) (mode : r 3 = 0) :
    formulaRun NativeExtra.rankProgram
      (formulaRun NativeExtra.choiceProgram (putRegister (putRegister r 4 0) 5 0)) = extraRegisters r := by
  obtain ⟨choiceEq, choiceClosed, choiceShape⟩ := ExtraOutput.checked_sound ExtraOutput.choice_checked
  obtain ⟨rankEq, rankClosed, rankShape⟩ := ExtraOutput.checked_sound ExtraOutput.rank_checked
  have choiceRun := formulaRun_symbolic choiceEq r
  have rankRun := formulaRun_symbolic rankEq r
  change formulaRun NativeExtra.choiceProgram (modelValues ExtraOutput.initial r) = modelValues afterChoice r at choiceRun
  change formulaRun NativeExtra.rankProgram (modelValues afterChoice r) = modelValues afterRank r at rankRun
  have input : modelValues ExtraOutput.initial r = putRegister (putRegister r 4 0) 5 0 := by
    simp only [ExtraOutput.initial, modelValues_put, modelValues_input, modelEval, Nat.cast_zero]
    rw [show putRegister r 3 0 = r by simpa only [mode] using I0451.Runtime.putRegister_read r 3]
  have choiceValue : modelEval r (afterChoice 1) = (choiceCode : V) := eval_closed _ choiceClosed r
  have rankValue : modelEval r (afterRank 1) = (rankCode : V) := eval_closed _ rankClosed r
  have choice : modelValues afterChoice r = storeFormula (modelValues ExtraOutput.initial r) (choiceCode : V) := by
    calc
      _ = modelValues (ExtraOutput.nextWord ExtraOutput.initial (afterChoice 1)) r := congrArg (fun bank => modelValues bank r) choiceShape
      _ = _ := by rw [next_formula, choiceValue]
  have rank : modelValues afterRank r = storeFormula (modelValues afterChoice r) (rankCode : V) := by
    calc
      _ = modelValues (ExtraOutput.nextWord afterChoice (afterRank 1)) r := congrArg (fun bank => modelValues bank r) rankShape
      _ = _ := by rw [next_formula, rankValue]
  rw [← input, choiceRun, rankRun, rank, choice, input] <;> rfl

private theorem choice_geometry : FormulaWords.Checks ExtraWords.firstLiteral (ExtraWords.choicePrefix ++ ExtraWords.choiceTail) :=
  FormulaWords.checks_append ExtraChoiceCheck.prefix_checked ExtraChoiceCheck.tail_checked

private theorem rank_geometry : FormulaWords.Checks NativeExtra.choiceBoundary NativeExtra.rankBlocks :=
  FormulaWords.checks_append ExtraRankCheckFirst.checked₁ (FormulaWords.checks_append ExtraRankCheckFirst.checked₂
    (FormulaWords.checks_append ExtraRankCheckFirst.checked₃ (FormulaWords.checks_append ExtraRankCheckLast.checked₄
      (FormulaWords.checks_append ExtraRankCheckLast.checked₅ ExtraRankCheckLast.checked₆))))

private theorem choice_program :
    FormulaWords.operations (ExtraWords.choicePrefix ++ ExtraWords.choiceTail) = NativeExtra.choiceProgram := by
  simp only [NativeExtra.choiceProgram, NativeExtra.beforeFirstEvaluation, FormulaWords.operations, List.flatMap_append]

private theorem choice_end :
    FormulaWords.finish ExtraWords.firstLiteral (ExtraWords.choicePrefix ++ ExtraWords.choiceTail) =
      NativeExtra.choiceBoundary := by decide +kernel

attribute [local irreducible] choiceCode rankCode formulaRun

/-- The two checked EXTRA words are emitted with their exact codes in
arbitrary arithmetic models, and the literal machine returns to fresh. -/
theorem AtRegisters.extra {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve Handler.extra.site r) (nonempty : reserve ≠ [])
    (mode : r 3 = 0) (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve (Seed.site .fresh) (extraRegisters r) := by
  have left : NativeControl.Drain (bits "1110100100101000") (bits "1110100100101010") 4 :=
    NativeResolver.drain_sound (by decide +kernel)
  have right : NativeControl.Drain (bits "1110100100101010") ExtraWords.firstLiteral 5 :=
    NativeResolver.drain_sound (by decide +kernel)
  have atDrain : AtRegisters start reserve (bits "1110100100101000") r := ModelAt.relabel h (by decide +kernel) (by decide)
  let cleared := putRegister (putRegister r 4 0) 5 0
  have ready : AtRegisters start reserve ExtraWords.firstLiteral cleared :=
    (atDrain.drain left nonempty (by decide)).drain right nonempty (by decide +kernel)
  have scratch6 : cleared 6 = 0 := by simpa [cleared, putRegister] using first
  have scratch7 : cleared 7 = 0 := by simpa [cleared, putRegister] using second
  let middle := formulaRun NativeExtra.choiceProgram cleared
  have choice : AtRegisters start reserve NativeExtra.choiceBoundary middle := by
    have path := (formula_replay choice_geometry (by decide +kernel)).2 start reserve cleared ready nonempty scratch6 scratch7
    rw [choice_program, choice_end] at path
    exact path
  have kept := formulaRun_preserves_scratch NativeExtra.choiceProgram cleared
  have last : AtRegisters start reserve (bits "111010010011") (formulaRun NativeExtra.rankProgram middle) :=
    (formula_replay rank_geometry (by decide +kernel)).2 start reserve middle choice nonempty
      (kept.1.trans scratch6) (kept.2.trans scratch7)
  simpa only [middle, cleared, extra_symbolic r mode] using last.return_extra

end PalomarI0469.ArithmeticMachine
