/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module
public import Turing.Arithmetic.Model.BasicLaws
public import Turing.Arithmetic.Model.Induction

/-! Peano arithmetic axioms and their direct semantic consequences. -/

@[expose] public section
namespace Turing.Arithmetic.Model
open FirstOrder FirstOrder.Language
open ParameterVector

/-- First-order Peano Arithmetic `PA` as an `L_arith.Theory`. -/
inductive IsPAAxiom : L_arith.Sentence → Prop
  | succNeZero : IsPAAxiom axSuccNeZero
  | succInj : IsPAAxiom axSuccInj
  | addZero : IsPAAxiom axAddZero
  | addSucc : IsPAAxiom axAddSucc
  | mulZero : IsPAAxiom axMulZero
  | mulSucc : IsPAAxiom axMulSucc
  | ind {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) : IsPAAxiom (axInd φ)

def PA : L_arith.Theory := { φ | IsPAAxiom φ }

/-! ## Direct consequences of the named PA theory -/

section PAAxioms

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_succ_ne_zero (x : A) : succA A x ≠ zeroA A := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.succNeZero
  simp only [Sentence.Realize, Formula.Realize, axSuccNeZero, BoundedFormula.realize_all,
    BoundedFormula.realize_not, eqFA, BoundedFormula.realize_bdEqual, realize_tSucc, realize_tZero,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x

theorem pa_succ_inj {x y : A} (hxy : succA A x = succA A y) : x = y := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.succInj
  simp only [Sentence.Realize, Formula.Realize, axSuccInj, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, eqFA, BoundedFormula.realize_bdEqual, realize_tSucc,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x y (by simpa [Fin.snoc] using hxy)

theorem pa_add_zero (x : A) : addA A x (zeroA A) = x := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.addZero
  simp only [Sentence.Realize, Formula.Realize, axAddZero, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tAdd, realize_tZero,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x

theorem pa_add_succ (x y : A) : addA A x (succA A y) = succA A (addA A x y) := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.addSucc
  simp only [Sentence.Realize, Formula.Realize, axAddSucc, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tAdd, realize_tSucc,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x y

theorem pa_mul_zero (x : A) : mulA A x (zeroA A) = zeroA A := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.mulZero
  simp only [Sentence.Realize, Formula.Realize, axMulZero, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tMul, realize_tZero,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x

theorem pa_mul_succ (x y : A) : mulA A x (succA A y) = addA A (mulA A x y) x := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.mulSucc
  simp only [Sentence.Realize, Formula.Realize, axMulSucc, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tMul, realize_tSucc, realize_tAdd,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x y

theorem pa_ind_raw {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) (ps : Fin n → A)
    (h0 : φ.Realize default (Fin.snoc ps (zeroA A)))
    (hs : ∀ x : A, φ.Realize default (Fin.snoc ps x) →
      φ.Realize default (Fin.snoc ps (succA A x))) :
    ∀ x : A, φ.Realize default (Fin.snoc ps x) :=
  (realize_axInd_iff φ).mp (@Theory.realize_sentence_of_mem _ A _ PA hPA _ (IsPAAxiom.ind φ))
    ps h0 hs

/-- The named PA theory supplies the elementary laws through their separate interface. -/
theorem pa_basicLaws : BasicLaws A where
  succ_ne_zero := pa_succ_ne_zero hPA
  succ_injective := fun _ _ => pa_succ_inj hPA
  add_zero := pa_add_zero hPA
  add_succ := pa_add_succ hPA
  mul_zero := pa_mul_zero hPA
  mul_succ := pa_mul_succ hPA

/-- PA admits any caller-selected subfamily of its full induction schema. -/
theorem pa_inductionFamily (family : InductionFamily) : family.Holds A :=
  fun _ φ _ ps h0 hs => pa_ind_raw hPA φ ps h0 hs

end PAAxioms

end Turing.Arithmetic.Model
