module
public import Turing.Calculus.GuardedEquations.Search.Model.SelectorCongruence
public import Turing.Calculus.GuardedEquations.Search.Model.CodedRewrite
public import Turing.Calibration.Filters.CodedUltrafilter
public import Turing.Calibration.Ground.GroundNames
@[expose] public section

namespace Turing.Equational.SearchProgram

open Turing.Calculus.RelationEquations
open Turing.Calibration.TermWords
open Turing.ArithmeticMachine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A collapse of the coded filter quotient gives a guarded
calculus proof in the same arithmetic model. -/
theorem modelDerives_of_selectorCollapse
    (collapsed : (stagedAlgebra (M := M)).constant .D = stagedAlgebra.constant .J) :
    ModelDerives (selectorConst (M := M) 1) (selectorConst 0) := by
  let a := (groundAlgebra (M := M)).constant .D
  let b := (groundAlgebra (M := M)).constant .J
  have original : Convertible (termTokens a.val) (termTokens b.val) :=
    Quotient.exact collapsed
  have related := filter_convertible_agrees original 0 StackAgreement.empty
  rw [(pushesSelectorValue a).2,(pushesSelectorValue b).2] at related
  have heads := related.2 0 (by simp [Arithmetic.zero_lt_one])
  simp only [nth_adjoin_zero] at heads
  change SelectorAgreement (selectorEval (application (.constant .D) ![]).val)
    (selectorEval (application (.constant .J) ![]).val) at heads
  rw [selectorEval_application,selectorEval_application] at heads
  simpa only [selectorApplication,selectorConstant,Arithmetic.pi₁_pair] using heads.2.2.1

end Turing.Equational.SearchProgram
