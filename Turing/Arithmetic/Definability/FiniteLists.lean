/- Adapted from cited upstream arithmetic simulation proofs. See Turing/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see Turing/NOTICE.md.
-/
module

public import Turing.Arithmetic.MathlibDefinability

/-! Definable predicates and relations are closed under quantification over a finite list. -/

@[expose] public section

namespace Turing.ModelMachine.Sigma1

open FirstOrder FirstOrder.Language

variable {A : Type} [L_arith.Structure A]

theorem definable2_exists_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∃ a ∈ xs, R a x y) := by
  induction xs with
  | nil =>
    refine Definable2.equiv (fun _ _ => ?_) (Definable2.const False)
    simp
  | cons a as ih =>
    have ha := hR a (by simp)
    have has := ih (fun b hb => hR b (by simp [hb]))
    refine Definable2.equiv (fun x y => ?_) (ha.or has)
    simp

theorem definable2_forall_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∀ a ∈ xs, R a x y) := by
  induction xs with
  | nil =>
    refine Definable2.equiv (fun _ _ => ?_) (Definable2.const True)
    simp
  | cons a as ih =>
    have ha := hR a (by simp)
    have has := ih (fun b hb => hR b (by simp [hb]))
    refine Definable2.equiv (fun x y => ?_) (ha.and has)
    simp

theorem definable1_exists_mem {α : Type*} (xs : List α) {P : α → A → Prop}
    (hP : ∀ a ∈ xs, Definable1 A (P a)) :
    Definable1 A (fun x => ∃ a ∈ xs, P a x) := by
  induction xs with
  | nil =>
    refine Definable1.equiv (fun _ => ?_) (Definable1.const False)
    simp
  | cons a as ih =>
    have ha := hP a (by simp)
    have has := ih (fun b hb => hP b (by simp [hb]))
    refine Definable1.equiv (fun x => ?_) (ha.or has)
    simp

end Turing.ModelMachine.Sigma1
