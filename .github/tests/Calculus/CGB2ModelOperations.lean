module
import Turing.Calculus.CGB2.BeforeAX.Internal.Arithmetic

set_option warningAsError true in
assert_not_imported Turing.ClassicalProof.Arithmetic.CertificateVerification
  Turing.Calculus.CGB2.BeforeAX.Internal.Compiler Turing.Calculus.CGB2.Proof.Elimination

open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.Calculus.CGB2

universe u
noncomputable example {A : Type u} [L_arith.Structure A] (axioms : AxiomPrefix A)
    (state : EnumeratorState A) : Option (EnumeratorState A) :=
  stepEnumerator (arithmeticOperations A) axioms state
