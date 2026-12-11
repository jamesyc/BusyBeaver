module
import Turing.Arithmetic.NativePA.Definability

set_option warningAsError true in
assert_not_imported Turing.ClassicalProof.Arithmetic.CertificateVerification
  Turing.RegisterMachine.ModelArithmetic Turing.RegisterMachine.ModelReachability

open Turing.Arithmetic.NativePA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.ClassicalProof.Arithmetic Turing.ModelMachine.Sigma1

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ℒₒᵣ-predicate (fun _ : V => True) := by
  let _ : PAStructure V := arithmeticStructure V
  exact definable1_raw (Definable1.const True)
