module
public import I0469.ArithmeticAX
public import I0469.ArithmeticSymbolic

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor cantorLeft cantorRight writeUnpaired)
open I0451.Runtime (putRegister scratchOne scratchTwo)
open ArithmeticDerivation (modelTag modelCodes)
open ArithmeticDerivation.ArithmeticValue (modelEval)
open SymbolicFormula (Value)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def axArguments (r : Fin 9 → V) : Fin 9 → V :=
  let rest := cantorRight (r 8)
  let stored := cantor (modelTag 2 (r 4) (r 5)) (cantor (r 1) (r 2))
  putRegister (putRegister (putRegister (putRegister r 1 (cantorLeft rest)) 2 stored)
    5 (r 5 + cantorLeft (r 8))) 8 (cantorRight rest)

private theorem read_arguments (r : Fin 9 → V) (first : r 6 = 0) (second : r 7 = 0) :
    axPrepared r = modelValues AXOutput.bodyInput (axArguments r) := by
  simp only [AXOutput.bodyInput, modelValues_put, modelValues_input, modelEval]
  funext i
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [axPrepared, axPushed, axArguments, transferRegisters, formulaRun, NativeAX.header, formulaMacro,
      emittedRegisters, savedRegisters, consRegisters, FormulaMacros.paramRank, readRegisters,
      NativeReader.Reader.source, NativeReader.Reader.destination, writeUnpaired, scratchOne, scratchTwo,
      putRegister, modelTag, first, second]

noncomputable def assembleRegisters (r : Fin 9 → V) : Fin 9 → V :=
  let template := NativeHilbert.template modelCodes
  let heads := template.heads (r 4) (r 5) (r 3) (r 1)
  putRegister (putRegister r 2 (heads.foldr cantor (r 2))) 1 (template.bundle (r 4) (r 5) (r 3))

private theorem fold_values (forms : List Value) (tail : Value) (r : Fin 9 → V) :
    modelEval r (forms.foldr Value.packed tail) = (forms.map (modelEval r)).foldr cantor (modelEval r tail) := by
  induction forms with
  | nil => rfl
  | cons f rest ih => simp only [List.foldr_cons, List.map_cons, modelEval, ih]

private theorem assemble_symbolic (r : Fin 9 → V) : modelValues AXOutput.bodyOutput r = assembleRegisters r := by
  have encoding : AXOutput.symbols = NativeHilbert.template ArithmeticDerivation.expressionCodes := rfl
  have heads : (AXOutput.symbols.heads (.input 4) (.input 5) (.input 3) (.input 1)).map (modelEval r) =
      (NativeHilbert.template modelCodes).heads (r 4) (r 5) (r 3) (r 1) := by
    rw [encoding]
    exact ArithmeticDerivation.ArithmeticValue.eval_heads r (.input 4) (.input 5) (.input 3) (.input 1)
  have bundle : modelEval r (AXOutput.symbols.bundle (.input 4) (.input 5) (.input 3)) =
      (NativeHilbert.template modelCodes).bundle (r 4) (r 5) (r 3) := by
    rw [encoding]
    exact ArithmeticDerivation.ArithmeticValue.eval_bundle r (.input 4) (.input 5) (.input 3)
  simp only [AXOutput.bodyOutput, modelValues_put, modelValues_input, fold_values, heads, bundle, modelEval,
    assembleRegisters]

noncomputable def axClean (r : Fin 9 → V) : Fin 9 → V :=
  let formula := if r 3 = r 4 ∨ r 3 = r 5 then 0 else r 1
  putRegister (putRegister (putRegister (putRegister (putRegister (putRegister r 1 formula) 3 0) 4 0) 5 0) 6 0) 7 0

private theorem clean_eq (r : Fin 9 → V) (left : r 6 = 0) (right : r 7 = 0) : axFinish r = axClean r := by
  have guard : (r 3 = r 4 ∨ r 3 = r 5) ↔ (r 4 = r 3 ∨ r 5 = r 3) := or_congr eq_comm eq_comm
  funext i
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  by_cases a : r 4 = r 3 <;> by_cases b : r 5 = r 3 <;>
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [axFinish, axClean, discardRegisters, compareClear, transferRegisters, duplicateRegisters, putRegister,
      left, right, a, b, guard]

noncomputable def axResult (r : Fin 9 → V) : Fin 9 → V := axClean (assembleRegisters (axArguments r))

/-- The literal AX effect reduces to the same fixed templates as the
internal proof-book evaluator. -/
theorem axRegisters_eval (r : Fin 9 → V) (first : r 6 = 0) (second : r 7 = 0) : axRegisters r = axResult r := by
  unfold axRegisters axResult
  rw [read_arguments r first second, formulaRun_symbolic AXOutput.body_symbolic, assemble_symbolic]
  apply clean_eq <;> simp [assembleRegisters, axArguments, putRegister, first, second]

end PalomarI0469.ArithmeticMachine
