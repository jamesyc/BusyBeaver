module
import Turing.FirstOrder.Definability.FiniteLists

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic.Model Turing.Arithmetic.Model.Language
  Turing.Arithmetic.Model.Semantics Turing.Arithmetic.Model.PA.Axioms Turing.Arithmetic.Model.PA.Coding
  Turing.RegisterMachine.ModelArithmetic Turing.ClassicalProof.Arithmetic.CertificateVerification

open _root_.FirstOrder Turing.FirstOrder
universe u v w z
variable {L : Language.{u, v}} {A : Type w} {B : Type z} [L.Structure A] [L.Structure B]

-- Nullary predicates do not require an inhabited carrier.
example : FiniteDefinable L A (fun _ : Fin 0 → A => True) := .const True

-- The same language works with independently universed carriers and unrestricted arity.
example : FiniteDefinable L A (fun xs : Fin 3 → A => xs 0 = xs 2) := .eq 0 2
example : FiniteDefinable L B (fun xs : Fin 4 → B => xs 1 = xs 3) := .eq 1 3

example {n m : ℕ} {P : (Fin m → A) → Prop} {fs : Fin m → (Fin n → A) → A}
    (hP : FiniteDefinable L A P) (hfs : ∀ i, FiniteDefinableFunction L A (fs i)) :
    FiniteDefinable L A (fun xs => P (fun i => fs i xs)) := hP.app hfs

example {α : Type*} {n : ℕ} (xs : List α) {P : α → (Fin n → B) → Prop}
    (h : ∀ a ∈ xs, FiniteDefinable L B (P a)) :
    FiniteDefinable L B (fun v => (∃ a ∈ xs, P a v) ∨ (∀ a ∈ xs, P a v)) :=
  (FiniteDefinable.exists_mem xs h).or (FiniteDefinable.forall_mem xs h)
