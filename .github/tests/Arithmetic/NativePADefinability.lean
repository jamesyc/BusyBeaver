module
import Turing.Arithmetic.NativePA.Definability

set_option warningAsError true in
assert_not_imported Turing.ClassicalProof.Arithmetic.CertificateVerification
  Turing.ClassicalProof.Arithmetic.Models Turing.Arithmetic.Model.PA.Coding
  Turing.RegisterMachine.ModelArithmetic Turing.RegisterMachine.ModelReachability

open Turing.Arithmetic.NativePA Turing.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.ClassicalProof.Arithmetic Turing.Arithmetic.Model

-- Every finite arity works without a PA-model assumption.
example {V : Type} [ORingStructure V] {n : Nat} :
    FFL.FirstOrder.Language.Definable ℒₒᵣ (fun _ : Fin n → V => True) := by
  let _ : PAStructure V := arithmeticStructure V
  exact definable_raw (FiniteDefinable.const True)

example {V : Type} [ORingStructure V] {n : Nat} (c : V) :
    FFL.FirstOrder.Language.DefinableFunction ℒₒᵣ (fun _ : Fin n → V => c) := by
  let _ : PAStructure V := arithmeticStructure V
  exact function_raw (FiniteDefinableFunction.const (⟨c⟩ : PAM V))
