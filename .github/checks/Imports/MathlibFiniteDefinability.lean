module
import Turing.Arithmetic.Definability.FiniteLists

set_option warningAsError true in
assert_not_imported Turing.Arithmetic.Model.PA.Axioms Turing.Arithmetic.Model.PA.Coding Turing.RegisterMachine.ModelArithmetic
  Turing.ClassicalProof.Arithmetic.CertificateVerification

open FirstOrder FirstOrder.Language Turing.Arithmetic.Model

variable {A : Type} [L_arith.Structure A]

example {α : Type} (xs : List α) {P : α → A → Prop}
    (h : ∀ a ∈ xs, Definable1 A (P a)) : Definable1 A (fun x => ∃ a ∈ xs, P a x) :=
  definable1_exists_mem xs h

example {α : Type} (xs : List α) {R : α → A → A → Prop}
    (h : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => (∃ a ∈ xs, R a x y) ∨ (∀ a ∈ xs, R a x y)) :=
  (definable2_exists_mem xs h).or (definable2_forall_mem xs h)
