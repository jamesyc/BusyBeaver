module
public import Turing.Calibration.Ground.GroundTerms
@[expose] public section

namespace Turing.Calibration.TermWords

open Turing.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.Machine.SourceWords (emitVector)
open Turing.Arithmetic.Machine.SourceCantor (pairValue)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem triangle_one : Arithmetic.Machine.SourceCantor.triangleValue (1 : M)=1 := by
  simpa only [zero_add,Arithmetic.Machine.SourceCantor.triangle_zero] using
    Arithmetic.Machine.SourceCantor.triangle_succ (0 : M)

theorem triangle_two : Arithmetic.Machine.SourceCantor.triangleValue (2 : M)=3 := by
  rw [← one_add_one_eq_two,Arithmetic.Machine.SourceCantor.triangle_succ,triangle_one,
    one_add_one_eq_two,two_add_one_eq_three]

theorem constD_word : termWord ((groundAlgebra (M := M)).constant .D).val=4 := by
  change emitVector (termTokens (application (.constant .D) ![]).val) 0 = _
  rw [application_tokens]
  have code : (⌜(show FilterLanguage.Func 0 from FunctionSymbol.constant .D)⌝ : M) = 1 := by
    change ((1 : Nat) : M) = 1
    exact Nat.cast_one
  simp [code,Arithmetic.Machine.SourceWords.cons,pairValue,
    triangle_one,triangle_two,one_add_one_eq_two,three_add_one_eq_four]

theorem constJ_word : termWord ((groundAlgebra (M := M)).constant .J).val=1 := by
  change emitVector (termTokens (application (.constant .J) ![]).val) 0 = _
  rw [application_tokens]
  have code : (⌜(show FilterLanguage.Func 0 from FunctionSymbol.constant .J)⌝ : M) = 0 := rfl
  simp [code,Arithmetic.Machine.SourceWords.cons,pairValue,triangle_one]

end Turing.Calibration.TermWords
