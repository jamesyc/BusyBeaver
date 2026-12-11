module
import Turing.RegisterMachine.ModelReachability

set_option warningAsError true in
assert_not_imported Turing.ClassicalProof.Arithmetic.CertificateVerification
  Turing.ClassicalProof.Arithmetic.Internal.ModelBridge

open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
open Turing.RegisterMachine.ModelReachability

example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : Nat}
    (program : Turing.RegisterMachine.Program (Fin R) (Fin P)) :
    Definable2 A (ArithRMReachesExistsCode A program) :=
  pa_definable2_arithRMReachesExists hPA program
