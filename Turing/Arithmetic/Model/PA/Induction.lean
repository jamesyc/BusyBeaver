/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module
public import Turing.Arithmetic.Model.PA.Axioms
public import Turing.Arithmetic.Model.Definability

/-! Induction in a PA model for arbitrary first-order definable predicates. -/

@[expose] public section
namespace Turing.Arithmetic.Model
open FirstOrder FirstOrder.Language

theorem pa_induction {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {P : A → Prop}
    (hP : Definable1 A P)
    (h0 : P (zeroA A)) (hs : ∀ x : A, P x → P (succA A x)) : ∀ x : A, P x := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  intro x
  rw [hφ x]
  exact induction_of_model hPA k φ trivial ps ((hφ (zeroA A)).mp h0)
    (fun y hy => (hφ (succA A y)).mp (hs y ((hφ y).mpr hy))) x

end Turing.Arithmetic.Model
