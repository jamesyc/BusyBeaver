/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Mathlib.ModelTheory.Semantics

/-! First-order PA over Mathlib’s language and its definability combinators. -/

@[expose] public section

namespace Turing.ModelMachine.Sigma1

open FirstOrder FirstOrder.Language

/-! ## First-Order Language of Arithmetic `L_arith = {0, S, +, *}` and `PA` -/

/-- Function symbols of first-order Peano arithmetic: `0`, `S`, `+`, `*`. -/
inductive ArithFunc : ℕ → Type
  | zero : ArithFunc 0
  | succ : ArithFunc 1
  | add : ArithFunc 2
  | mul : ArithFunc 2
  deriving DecidableEq

/-- First-order language of Peano arithmetic `L_arith = {0, S, +, *}` (with built-in `=`). -/
def L_arith : Language.{0, 0} where
  Functions := ArithFunc
  Relations _ := Empty

/-- Bound variable `i : Fin n` as an `L_arith`-term. -/
abbrev bvarA {α : Type*} {n : ℕ} (i : Fin n) : L_arith.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Constant `0` as an `L_arith`-term. -/
abbrev tZero {α : Type*} {n : ℕ} : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.zero Fin.elim0

/-- Successor `S t` as an `L_arith`-term. -/
abbrev tSucc {α : Type*} {n : ℕ} (t : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.succ ![t]

/-- Addition `t₁ + t₂` as an `L_arith`-term. -/
abbrev tAdd {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.add ![t₁, t₂]

/-- Multiplication `t₁ * t₂` as an `L_arith`-term. -/
abbrev tMul {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.mul ![t₁, t₂]

/-- Standard numeral `S^k(0)` as an `L_arith`-term. -/
def numTerm {α : Type*} {n : ℕ} : ℕ → L_arith.Term (α ⊕ Fin n)
  | 0 => tZero
  | k + 1 => tSucc (numTerm k)

/-- Atomic equality formula `t₁ = t₂` in `L_arith`. -/
abbrev eqFA {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.BoundedFormula α n :=
  t₁.bdEqual t₂

/-- Standard `L_arith`-structure on `ℕ`. -/
instance instArithNat : L_arith.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := Empty.elim r

section ArithOps

variable (A : Type) [L_arith.Structure A]

def zeroA : A := Structure.funMap (L := L_arith) ArithFunc.zero Fin.elim0
def succA (x : A) : A := Structure.funMap (L := L_arith) ArithFunc.succ ![x]
def addA (x y : A) : A := Structure.funMap (L := L_arith) ArithFunc.add ![x, y]
def mulA (x y : A) : A := Structure.funMap (L := L_arith) ArithFunc.mul ![x, y]

def ofNatA : ℕ → A
  | 0 => zeroA A
  | k + 1 => succA A (ofNatA k)

def leA (x y : A) : Prop := ∃ z : A, addA A x z = y
def ltA (x y : A) : Prop := ∃ z : A, addA A x (succA A z) = y

end ArithOps

@[simp] theorem realize_tZero {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (v : α → A) (xs : Fin n → A) :
    (tZero (α := α) (n := n)).realize (Sum.elim v xs) = zeroA A := by
  simp only [zeroA, Term.realize]
  congr 1; funext i; exact Fin.elim0 i

@[simp] theorem realize_tSucc {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tSucc t).realize (Sum.elim v xs) = succA A (t.realize (Sum.elim v xs)) := by
  simp only [succA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl

@[simp] theorem realize_tAdd {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tAdd t₁ t₂).realize (Sum.elim v xs) =
      addA A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [addA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem realize_tMul {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tMul t₁ t₂).realize (Sum.elim v xs) =
      mulA A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [mulA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem realize_numTerm {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (k : ℕ) (v : α → A) (xs : Fin n → A) :
    (numTerm (α := α) (n := n) k).realize (Sum.elim v xs) = ofNatA A k := by
  induction k with
  | zero => simp [numTerm, ofNatA]
  | succ k ih => simp [numTerm, ofNatA, ih]

private theorem snoc_last' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) :
    (Fin.snoc xs a : Fin (n + 1) → A) (Fin.last n) = a :=
  @Fin.snoc_last n (fun _ => A) a xs

private theorem snoc_castSucc' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (i : Fin n) :
    (Fin.snoc xs a : Fin (n + 1) → A) i.castSucc = xs i :=
  @Fin.snoc_castSucc n (fun _ => A) a xs i

namespace ParameterVector

theorem snoc_apply' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (i : Fin (n + 1)) :
    (Fin.snoc xs a : Fin (n + 1) → A) i = if h : i.val < n then xs ⟨i.val, h⟩ else a := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [j.isLt]

theorem snoc_lt {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (k : ℕ)
    (hk : k < n) (hk1 : k < n + 1 := Nat.lt_succ_of_lt hk) :
    (Fin.snoc xs a : Fin (n + 1) → A) ⟨k, hk1⟩ = xs ⟨k, hk⟩ := by
  simp [snoc_apply', hk]

theorem snoc_eq {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (k : ℕ)
    (hk : k = n) (hk1 : k < n + 1 := hk ▸ Nat.lt_succ_self n) :
    (Fin.snoc xs a : Fin (n + 1) → A) ⟨k, hk1⟩ = a := by
  subst hk; exact snoc_last' xs a

end ParameterVector

open ParameterVector

/-- Reindex bound variables of a `BoundedFormula` along `f : Fin m → Fin n`. -/
def reindex {L : Language} {α : Type*} :
    {m n : ℕ} → (Fin m → Fin n) → L.BoundedFormula α m → L.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts => .rel R (fun i => (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ ψ => .imp (reindex f φ) (reindex f ψ)
  | _, n, f, .all φ => .all (reindex (Fin.lastCases (Fin.last n) fun i => (f i).castSucc) φ)

private theorem elim_comp_map {α M : Type*} {m n : ℕ}
    (f : Fin m → Fin n) (v : α → M) (xs : Fin n → M) :
    Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
  funext s; rcases s with _ | _ <;> rfl

theorem realize_reindex {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin n → M) :
    (reindex f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  induction φ generalizing n with
  | falsum => simp [reindex, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp [reindex, BoundedFormula.Realize, Term.realize_relabel, elim_comp_map]
  | rel R ts =>
    simp [reindex, BoundedFormula.Realize, Term.realize_relabel, elim_comp_map]
  | imp φ ψ ih1 ih2 => simp [reindex, ih1, ih2]
  | all φ ih =>
    simp only [reindex, BoundedFormula.realize_all]
    refine forall_congr' fun a => ?_
    rw [ih]
    have heq : Fin.snoc xs a ∘ Fin.lastCases (Fin.last n) (fun i => (f i).castSucc) =
        Fin.snoc (xs ∘ f) a := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [heq]

/-- Axiom `∀ x, S x ≠ 0`. -/
def axSuccNeZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tSucc (bvarA 0)) tZero).not

/-- Axiom `∀ x y, S x = S y → x = y`. -/
def axSuccInj : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (eqFA (tSucc (bvarA 0)) (tSucc (bvarA 1))).imp (eqFA (bvarA 0) (bvarA 1))

/-- Axiom `∀ x, x + 0 = x`. -/
def axAddZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tAdd (bvarA 0) tZero) (bvarA 0))

/-- Axiom `∀ x y, x + S y = S (x + y)`. -/
def axAddSucc : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    eqFA (tAdd (bvarA 0) (tSucc (bvarA 1))) (tSucc (tAdd (bvarA 0) (bvarA 1)))

/-- Axiom `∀ x, x * 0 = 0`. -/
def axMulZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tMul (bvarA 0) tZero) tZero)

/-- Axiom `∀ x y, x * S y = x * y + x`. -/
def axMulSucc : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    eqFA (tMul (bvarA 0) (tSucc (bvarA 1))) (tAdd (tMul (bvarA 0) (bvarA 1)) (bvarA 0))

/-- Index map for replacing induction variable `n` with `n + 1` in `axInd`. -/
def indStepIdx (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.lastCases ⟨n + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩)

/-- Induction axiom for `φ(p₀, ..., p_{n-1}, x)`:
`∀ p̄, (∃ z, z = 0 ∧ φ(p̄, z)) → (∀ x, φ(p̄, x) → ∀ y, y = S x → φ(p̄, y)) → ∀ x, φ(p̄, x)`. -/
def axInd {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) : L_arith.Sentence :=
  BoundedFormula.alls <|
    (BoundedFormula.ex (eqFA (bvarA (Fin.last n)) tZero ⊓ φ)).imp <|
    (BoundedFormula.all <| φ.imp <| BoundedFormula.all <|
      (eqFA (bvarA (Fin.last (n + 1))) (tSucc (bvarA ⟨n, by omega⟩))).imp
        (reindex (indStepIdx n) φ)).imp <|
    BoundedFormula.all φ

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

private theorem realize_axInd_iff {A : Type} [L_arith.Structure A] {n : ℕ}
    (φ : L_arith.BoundedFormula Empty (n + 1)) :
    (A ⊨ axInd φ) ↔
      ∀ ps : Fin n → A,
        φ.Realize default (Fin.snoc ps (zeroA A)) →
        (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) →
        ∀ x : A, φ.Realize default (Fin.snoc ps x) := by
  rw [Sentence.Realize, axInd, BoundedFormula.realize_alls]
  refine forall_congr' fun ps => ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, realize_reindex, eqFA, BoundedFormula.realize_bdEqual, bvarA,
    Term.realize_var, Sum.elim_inr, realize_tZero, realize_tSucc]
  have hbase : (∃ z : A, ((Fin.snoc ps z : Fin (n + 1) → A) (Fin.last n) = zeroA A) ∧
    φ.Realize default (Fin.snoc ps z)) ↔
      φ.Realize default (Fin.snoc ps (zeroA A)) := by
    constructor
    · rintro ⟨z, hz, hφ⟩
      rw [snoc_last'] at hz
      rwa [← hz]
    · intro hφ
      exact ⟨zeroA A, by simp, hφ⟩
  have hstep : (∀ x : A, φ.Realize default (Fin.snoc ps x) → ∀ y : A,
      ((Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) (Fin.last (n + 1)) =
        succA A ((Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) ⟨n, by omega⟩)) →
      φ.Realize default (Fin.snoc (Fin.snoc ps x) y ∘ indStepIdx n)) ↔
      (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) :=
        by
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    constructor
    · intro h
      have h' := h (succA A x) (by simp [snoc_apply'])
      have hcomp : Fin.snoc (Fin.snoc ps x) (succA A x) ∘ indStepIdx n = Fin.snoc ps (succA A x) :=
        by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
          rw [snoc_last', snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc]
          rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
      rwa [hcomp] at h'
    · intro h y hy
      rw [snoc_last'] at hy
      have hcast : (Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) ⟨n, by omega⟩ = x := by
        simp [snoc_apply']
      rw [hcast] at hy
      have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ indStepIdx n = Fin.snoc ps y := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
          rw [snoc_last', snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc]
          rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
      rw [hcomp, hy]
      exact h
  rw [hbase, hstep]

/-! ## Basic `PA` Axioms & Definability Combinators -/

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

end PAAxioms

/-- Unary predicate `P : A → Prop` definable by an `L_arith`-formula with parameters in `A`. -/
def Definable1 (A : Type) [L_arith.Structure A] (P : A → Prop) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L_arith.BoundedFormula Empty (k + 1)),
    ∀ x : A, P x ↔ φ.Realize default (Fin.snoc ps x)

/-- Binary predicate `R : A → A → Prop` definable by an `L_arith`-formula with parameters in `A`. -/
def Definable2 (A : Type) [L_arith.Structure A] (R : A → A → Prop) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L_arith.BoundedFormula Empty (k + 2)),
    ∀ x y : A, R x y ↔ φ.Realize default (Fin.snoc (Fin.snoc ps x) y)

/-- Unary function `f : A → A` whose graph is definable by an `L_arith`-formula with parameters in
`A`. -/
def DefinableFun1 (A : Type) [L_arith.Structure A] (f : A → A) : Prop :=
  Definable2 A (fun x y => f x = y)

/-- Binary function `g : A → A → A` whose graph is definable by an `L_arith`-formula with parameters
in `A`. -/
def DefinableFun2 (A : Type) [L_arith.Structure A] (g : A → A → A) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L_arith.BoundedFormula Empty (k + 3)),
    ∀ x y z : A, g x y = z ↔ φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z)

section VecHelpers

private def appendVec {A : Type} {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) :
    Fin (k₁ + k₂) → A :=
  fun i => if h : i.val < k₁ then ps₁ ⟨i.val, h⟩ else ps₂ ⟨i.val - k₁, by omega⟩

private theorem appendVec_left {A : Type} {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A)
    (i : ℕ) (hi : i < k₁) (hik : i < k₁ + k₂ := by omega) :
    appendVec ps₁ ps₂ ⟨i, hik⟩ = ps₁ ⟨i, hi⟩ :=
  dite_eq_left hi

private theorem appendVec_right {A : Type} {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A)
    (i : ℕ) (h1 : ¬ i < k₁) (hi2 : i - k₁ < k₂) (hik : i < k₁ + k₂ := by omega) :
    appendVec ps₁ ps₂ ⟨i, hik⟩ = ps₂ ⟨i - k₁, hi2⟩ :=
  dite_eq_right h1

private def shiftLeftIdx (k₁ k₂ m : ℕ) : Fin (k₁ + m) → Fin (k₁ + k₂ + m) :=
  fun i => if h : i.val < k₁ then ⟨i.val, by omega⟩ else ⟨i.val + k₂, by omega⟩

private def shiftRightIdx (k₁ k₂ m : ℕ) : Fin (k₂ + m) → Fin (k₁ + k₂ + m) :=
  fun i => ⟨k₁ + i.val, by omega⟩

private theorem snoc_appendVec_shiftLeft {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x : A) :
    Fin.snoc (appendVec ps₁ ps₂) x ∘ shiftLeftIdx k₁ k₂ 1 = Fin.snoc ps₁ x := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftLeftIdx]
  by_cases h1 : i < k₁
  · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_left _ _ _ h1]
  · rw [dite_eq_right h1, snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

private theorem snoc_appendVec_shiftRight {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x : A) :
    Fin.snoc (appendVec ps₁ ps₂) x ∘ shiftRightIdx k₁ k₂ 1 = Fin.snoc ps₂ x := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftRightIdx]
  by_cases h1 : i < k₂
  · rw [snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_right _ _ _ (by omega) (by omega)]
    exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
  · rw [snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

private theorem snoc2_appendVec_shiftLeft {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x y : A) :
    Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y ∘ shiftLeftIdx k₁ k₂ 2 =
      Fin.snoc (Fin.snoc ps₁ x) y := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftLeftIdx]
  by_cases h1 : i < k₁
  · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
      snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_left _ _ _ h1]
  · by_cases h2 : i = k₁
    · rw [dite_eq_right h1, snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
    · rw [dite_eq_right h1, snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

private theorem snoc2_appendVec_shiftRight {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x y : A) :
    Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y ∘ shiftRightIdx k₁ k₂ 2 =
      Fin.snoc (Fin.snoc ps₂ x) y := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftRightIdx]
  by_cases h1 : i < k₂
  · rw [snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
      snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_right _ _ _ (by omega) (by omega)]
    exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
  · by_cases h2 : i = k₂
    · rw [snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
    · rw [snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

end VecHelpers

section DefinableCombinators

variable {A : Type} [L_arith.Structure A]

theorem Definable1.const (P : Prop) : Definable1 A (fun _ => P) := by
  by_cases hP : P
  · exact ⟨0, Fin.elim0, (⊥ : L_arith.BoundedFormula Empty 1).not, fun _ => by simp [hP]⟩
  · exact ⟨0, Fin.elim0, ⊥, fun _ => by simp [hP]⟩

theorem Definable1.not {P : A → Prop} (hP : Definable1 A P) : Definable1 A (fun x => ¬ P x) := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  exact ⟨k, ps, φ.not, fun x => by simp [hφ x]⟩

theorem Definable1.and {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x ∧ Q x) := by
  rcases hP with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 1) φ₁ ⊓ reindex (shiftRightIdx k₁ k₂ 1) φ₂, fun x => ?_⟩
  simp only [BoundedFormula.realize_inf, realize_reindex, snoc_appendVec_shiftLeft,
    snoc_appendVec_shiftRight, hφ₁ x, hφ₂ x]

theorem Definable1.or {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x ∨ Q x) := by
  rcases hP with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 1) φ₁ ⊔ reindex (shiftRightIdx k₁ k₂ 1) φ₂, fun x => ?_⟩
  simp only [BoundedFormula.realize_sup, realize_reindex, snoc_appendVec_shiftLeft,
    snoc_appendVec_shiftRight, hφ₁ x, hφ₂ x]

theorem Definable1.imp {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x → Q x) := by
  rcases hP with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    (reindex (shiftLeftIdx k₁ k₂ 1) φ₁).imp (reindex (shiftRightIdx k₁ k₂ 1) φ₂), fun x => ?_⟩
  simp only [BoundedFormula.realize_imp, realize_reindex, snoc_appendVec_shiftLeft,
    snoc_appendVec_shiftRight, hφ₁ x, hφ₂ x]

theorem Definable1.ex {R : A → A → Prop} (hR : Definable2 A R) :
    Definable1 A (fun x => ∃ y : A, R x y) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  refine ⟨k, ps, BoundedFormula.ex φ, fun x => ?_⟩
  simp only [BoundedFormula.realize_ex]
  exact exists_congr fun y => hφ x y

theorem Definable1.all {R : A → A → Prop} (hR : Definable2 A R) :
    Definable1 A (fun x => ∀ y : A, R x y) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  refine ⟨k, ps, BoundedFormula.all φ, fun x => ?_⟩
  simp only [BoundedFormula.realize_all]
  exact forall_congr' fun y => hφ x y

theorem Definable2.const (R : Prop) : Definable2 A (fun _ _ => R) := by
  by_cases hR : R
  · exact ⟨0, Fin.elim0, (⊥ : L_arith.BoundedFormula Empty 2).not, fun _ _ => by simp [hR]⟩
  · exact ⟨0, Fin.elim0, ⊥, fun _ _ => by simp [hR]⟩

theorem Definable2.of_left {P : A → Prop} (hP : Definable1 A P) :
    Definable2 A (fun x _ => P x) := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 1) → Fin (k + 2) :=
    Fin.lastCases ⟨k, by omega⟩ (fun i => ⟨i.val, by omega⟩)
  refine ⟨k, ps, reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ idx = Fin.snoc ps x := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, Fin.lastCases_last]
      rw [snoc_last', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ rfl]
    · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc]
      rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
  rw [realize_reindex, hcomp, ← hφ x]

theorem Definable2.of_right {P : A → Prop} (hP : Definable1 A P) :
    Definable2 A (fun _ y => P y) := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 1) → Fin (k + 2) :=
    Fin.lastCases ⟨k + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩)
  refine ⟨k, ps, reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ idx = Fin.snoc ps y := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, Fin.lastCases_last]
      rw [snoc_last', snoc_eq _ _ _ rfl]
    · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc]
      rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
  rw [realize_reindex, hcomp, ← hφ y]

theorem Definable2.swap {R : A → A → Prop} (hR : Definable2 A R) :
    Definable2 A (fun x y => R y x) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 2) → Fin (k + 2) :=
    Fin.lastCases ⟨k, by omega⟩ (Fin.lastCases ⟨k + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩))
  refine ⟨k, ps, reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ idx = Fin.snoc (Fin.snoc ps y) x := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, Fin.lastCases_last]
      rw [snoc_last', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ rfl]
    · refine Fin.lastCases ?_ (fun r => ?_) j
      · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [snoc_castSucc', snoc_last', snoc_eq _ _ _ rfl]
      · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc]
        rw [snoc_castSucc', snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ r.isLt]
  rw [realize_reindex, hcomp, ← hφ y x]

theorem Definable2.and {R₁ R₂ : A → A → Prop} (h1 : Definable2 A R₁) (h2 : Definable2 A R₂) :
    Definable2 A (fun x y => R₁ x y ∧ R₂ x y) := by
  rcases h1 with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases h2 with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 2) φ₁ ⊓ reindex (shiftRightIdx k₁ k₂ 2) φ₂, fun x y => ?_⟩
  simp only [BoundedFormula.realize_inf, realize_reindex, snoc2_appendVec_shiftLeft,
    snoc2_appendVec_shiftRight, hφ₁ x y, hφ₂ x y]

theorem Definable2.or {R₁ R₂ : A → A → Prop} (h1 : Definable2 A R₁) (h2 : Definable2 A R₂) :
    Definable2 A (fun x y => R₁ x y ∨ R₂ x y) := by
  rcases h1 with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases h2 with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 2) φ₁ ⊔ reindex (shiftRightIdx k₁ k₂ 2) φ₂, fun x y => ?_⟩
  simp only [BoundedFormula.realize_sup, realize_reindex, snoc2_appendVec_shiftLeft,
    snoc2_appendVec_shiftRight, hφ₁ x y, hφ₂ x y]

theorem Definable2.imp {R₁ R₂ : A → A → Prop} (h1 : Definable2 A R₁) (h2 : Definable2 A R₂) :
    Definable2 A (fun x y => R₁ x y → R₂ x y) := by
  rcases h1 with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases h2 with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    (reindex (shiftLeftIdx k₁ k₂ 2) φ₁).imp (reindex (shiftRightIdx k₁ k₂ 2) φ₂), fun x y => ?_⟩
  simp only [BoundedFormula.realize_imp, realize_reindex, snoc2_appendVec_shiftLeft,
    snoc2_appendVec_shiftRight, hφ₁ x y, hφ₂ x y]

theorem DefinableFun1.id : DefinableFun1 A (fun x => x) :=
  ⟨0, Fin.elim0, eqFA (bvarA 0) (bvarA 1), fun x y => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun1.const (c : A) : DefinableFun1 A (fun _ => c) :=
  ⟨1, ![c], eqFA (bvarA 0) (bvarA 2), fun x y => by simp⟩

theorem DefinableFun1.succ : DefinableFun1 A (succA A) :=
  ⟨0, Fin.elim0, eqFA (tSucc (bvarA 0)) (bvarA 1), fun x y => by simp [snoc_apply']⟩

theorem DefinableFun2.add : DefinableFun2 A (addA A) :=
  ⟨0, Fin.elim0, eqFA (tAdd (bvarA 0) (bvarA 1)) (bvarA 2), fun x y z => by
    simp only [eqFA, BoundedFormula.realize_bdEqual, bvarA, realize_tAdd, Term.realize_var,
      Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.mul : DefinableFun2 A (mulA A) :=
  ⟨0, Fin.elim0, eqFA (tMul (bvarA 0) (bvarA 1)) (bvarA 2), fun x y z => by
    simp only [eqFA, BoundedFormula.realize_bdEqual, bvarA, realize_tMul, Term.realize_var,
      Sum.elim_inr, snoc_apply']
    rfl⟩

theorem Definable1.eq_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => f x = g x) := by
  have heq : (fun x : A => f x = g x) = fun x => ∃ y : A, f x = y ∧ g x = y := by
    funext x; exact propext ⟨fun hxy => ⟨f x, rfl, hxy.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  rw [heq]; exact Definable1.ex (hf.and hg)

theorem Definable1.comp_fun {P : A → Prop} {f : A →
    A} (hP : Definable1 A P) (hf : DefinableFun1 A f) :
    Definable1 A (fun x => P (f x)) := by
  have heq : (fun x : A => P (f x)) = fun x => ∃ y : A, f x = y ∧ P y := by
    funext x; exact propext ⟨fun hp => ⟨f x, rfl, hp⟩, fun ⟨y, hy, hp⟩ => hy ▸ hp⟩
  rw [heq]; exact Definable1.ex (hf.and (Definable2.of_right hP))

theorem DefinableFun1.comp {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => f (g x)) := by
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  -- Vars: 0..k1+k2-1 = ps, k1+k2 = x, k1+k2+1 = y, k1+k2+2 = z
  let idxG : Fin (k₂ + 2) → Fin (k₁ + k₂ + 3) := fun i =>
    if h : i.val < k₂ then ⟨k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨k₁ + k₂, by omega⟩
    else ⟨k₁ + k₂ + 2, by omega⟩
  let idxF : Fin (k₁ + 2) → Fin (k₁ + k₂ + 3) := fun i =>
    if h : i.val < k₁ then ⟨i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨k₁ + k₂ + 2, by omega⟩
    else ⟨k₁ + k₂ + 1, by omega⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    BoundedFormula.ex (reindex idxG φ₂ ⊓ reindex idxF φ₁), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have hcompG : ∀ z : A, Fin.snoc (Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y) z ∘ idxG =
      Fin.snoc (Fin.snoc ps₂ x) z := fun z => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxG]
    by_cases h1 : i < k₂
    · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1,
        appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2 : i = k₂
      · rw [dite_eq_right h1, dite_eq_left h2, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
      · rw [dite_eq_right h1, dite_eq_right h2, snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  have hcompF : ∀ z : A, Fin.snoc (Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y) z ∘ idxF =
      Fin.snoc (Fin.snoc ps₁ z) y := fun z => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxF]
    by_cases h1 : i < k₁
    · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1,
        appendVec_left _ _ _ h1]
    · by_cases h2 : i = k₁
      · rw [dite_eq_right h1, dite_eq_left h2, snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
      · rw [dite_eq_right h1, dite_eq_right h2, snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxy
    refine ⟨g x, (hφ₂ x (g x)).mp rfl |> fun hg' => ?_, (hφ₁ (g x) y).mp hxy |> fun hf' => ?_⟩
    · rwa [hcompG (g x)]
    · rwa [hcompF (g x)]
  · rintro ⟨z, hz1, hz2⟩
    rw [hcompG z] at hz1; rw [hcompF z] at hz2
    have hgx : g x = z := (hφ₂ x z).mpr hz1
    have hfy : f z = y := (hφ₁ z y).mpr hz2
    rw [hgx, hfy]

theorem DefinableFun1.app2 {g : A → A → A} {f₁ f₂ : A → A}
    (hg : DefinableFun2 A g) (hf₁ : DefinableFun1 A f₁) (hf₂ : DefinableFun1 A f₂) :
    DefinableFun1 A (fun x => g (f₁ x) (f₂ x)) := by
  rcases hg with ⟨kg, psg, φg, hφg⟩
  rcases hf₁ with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hf₂ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let ps : Fin (kg + (k₁ + k₂)) → A := appendVec psg (appendVec ps₁ ps₂)
  -- Vars: ps (0..K-1), x (K), y (K+1), z1 (K+2), z2 (K+3)
  let K := kg + (k₁ + k₂)
  let idx1 : Fin (k₁ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₁ then ⟨kg + i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₂ then ⟨kg + k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K, by omega⟩
    else ⟨K + 3, by omega⟩
  let idxG : Fin (kg + 3) → Fin (K + 4) := fun i =>
    if h : i.val < kg then ⟨i.val, by omega⟩
    else if h1 : i.val = kg then ⟨K + 2, by omega⟩
    else if h2 : i.val = kg + 1 then ⟨K + 3, by omega⟩
    else ⟨K + 1, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxG φg)), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ x) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have hG : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idxG =
      Fin.snoc (Fin.snoc (Fin.snoc psg z1) z2) y := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxG, ps]
    by_cases h1' : i < kg
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kg
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kg + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxy
    refine ⟨f₁ x, f₂ x, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x (f₁ x)).mp rfl
    · rw [h2]; exact (hφ₂ x (f₂ x)).mp rfl
    · rw [hG]; exact (hφg (f₁ x) (f₂ x) y).mp hxy
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzG⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hG] at hzG
    rw [(hφ₁ x z1).mpr hz1, (hφ₂ x z2).mpr hz2, (hφg z1 z2 y).mpr hzG]

theorem pa_induction {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {P : A → Prop}
    (hP : Definable1 A P)
    (h0 : P (zeroA A)) (hs : ∀ x : A, P x → P (succA A x)) : ∀ x : A, P x := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  intro x
  rw [hφ x]
  exact pa_ind_raw hPA φ ps ((hφ (zeroA A)).mp h0)
    (fun y hy => (hφ (succA A y)).mp (hs y ((hφ y).mpr hy))) x

theorem Definable1.eq_const_right {c : A} {f : A → A} (hf : DefinableFun1 A f) :
    Definable1 A (fun x => f x = c) :=
  Definable1.eq_funs hf (DefinableFun1.const c)

theorem Definable2.eq_left_right : Definable2 A (fun x y : A => x = y) :=
  ⟨0, Fin.elim0, eqFA (bvarA 0) (bvarA 1), fun x y => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem Definable2.le : Definable2 A (leA A) := by
  have h : ∀ x y : A, leA A x y ↔ ∃ z : A, addA A x z = y := fun _ _ => Iff.rfl
  exact ⟨0, Fin.elim0, BoundedFormula.ex (eqFA (tAdd (bvarA 0) (bvarA 2)) (bvarA 1)),
    fun x y => by simp [leA, BoundedFormula.realize_ex, eqFA, BoundedFormula.realize_bdEqual,
      realize_tAdd, bvarA, Term.realize_var, snoc_apply']⟩

theorem Definable2.lt : Definable2 A (ltA A) :=
  ⟨0, Fin.elim0, BoundedFormula.ex (eqFA (tAdd (bvarA 0) (tSucc (bvarA 2))) (bvarA 1)),
    fun x y => by simp [ltA, BoundedFormula.realize_ex, eqFA, BoundedFormula.realize_bdEqual,
      realize_tAdd, realize_tSucc, bvarA, Term.realize_var, snoc_apply']⟩

theorem Definable1.comp2 {R : A → A → Prop} {f g : A → A}
    (hR : Definable2 A R) (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => R (f x) (g x)) := by
  rcases hR with ⟨kr, psr, φr, hφr⟩
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kr + (k₁ + k₂)
  let ps : Fin K → A := appendVec psr (appendVec ps₁ ps₂)
  let idx1 : Fin (k₁ + 2) → Fin (K + 3) := fun i =>
    if h : i.val < k₁ then ⟨kr + i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 1, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 3) := fun i =>
    if h : i.val < k₂ then ⟨kr + k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idxR : Fin (kr + 2) → Fin (K + 3) := fun i =>
    if h : i.val < kr then ⟨i.val, by omega⟩
    else if h' : i.val = kr then ⟨K + 1, by omega⟩
    else ⟨K + 2, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxR φr)), fun x => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc ps x) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc ps x) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ x) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have hR' : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc ps x) z1) z2 ∘ idxR =
      Fin.snoc (Fin.snoc psr z1) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxR, ps]
    by_cases h1' : i < kr
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kr
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hrx
    refine ⟨f x, g x, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x (f x)).mp rfl
    · rw [h2]; exact (hφ₂ x (g x)).mp rfl
    · rw [hR']; exact (hφr (f x) (g x)).mp hrx
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzr⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hR'] at hzr
    rw [(hφ₁ x z1).mpr hz1, (hφ₂ x z2).mpr hz2]
    exact (hφr z1 z2).mpr hzr

theorem Definable2.comp2 {R : A → A → Prop} {f g : A → A}
    (hR : Definable2 A R) (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable2 A (fun x y => R (f x) (g y)) := by
  rcases hR with ⟨kr, psr, φr, hφr⟩
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kr + (k₁ + k₂)
  let ps : Fin K → A := appendVec psr (appendVec ps₁ ps₂)
  let idx1 : Fin (k₁ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₁ then ⟨kr + i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₂ then ⟨kr + k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K + 1, by omega⟩
    else ⟨K + 3, by omega⟩
  let idxR : Fin (kr + 2) → Fin (K + 4) := fun i =>
    if h : i.val < kr then ⟨i.val, by omega⟩
    else if h' : i.val = kr then ⟨K + 2, by omega⟩
    else ⟨K + 3, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxR φr)), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ y) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have hR' : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idxR =
      Fin.snoc (Fin.snoc psr z1) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxR, ps]
    by_cases h1' : i < kr
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kr
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hrx
    refine ⟨f x, g y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x (f x)).mp rfl
    · rw [h2]; exact (hφ₂ y (g y)).mp rfl
    · rw [hR']; exact (hφr (f x) (g y)).mp hrx
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzr⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hR'] at hzr
    rw [(hφ₁ x z1).mpr hz1, (hφ₂ y z2).mpr hz2]
    exact (hφr z1 z2).mpr hzr

theorem Definable1.le_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => leA A (f x) (g x)) :=
  Definable1.comp2 Definable2.le hf hg

theorem Definable1.lt_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => ltA A (f x) (g x)) :=
  Definable1.comp2 Definable2.lt hf hg

theorem DefinableFun1.add_left (c : A) : DefinableFun1 A (fun x => addA A c x) :=
  DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const c) DefinableFun1.id

theorem DefinableFun1.add_right (c : A) : DefinableFun1 A (fun x => addA A x c) :=
  DefinableFun1.app2 DefinableFun2.add DefinableFun1.id (DefinableFun1.const c)

theorem DefinableFun1.mul_left (c : A) : DefinableFun1 A (fun x => mulA A c x) :=
  DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const c) DefinableFun1.id

theorem DefinableFun1.mul_right (c : A) : DefinableFun1 A (fun x => mulA A x c) :=
  DefinableFun1.app2 DefinableFun2.mul DefinableFun1.id (DefinableFun1.const c)

end DefinableCombinators

section Definable2Combinators

variable {A : Type} [L_arith.Structure A]

theorem Definable1.equiv {P Q : A → Prop} (h : ∀ x, P x ↔ Q x) (hQ : Definable1 A Q) :
    Definable1 A P := by
  have heq : P = Q := funext fun x => propext (h x)
  rwa [heq]

theorem Definable2.equiv {R₁ R₂ : A → A → Prop} (h : ∀ x y, R₁ x y ↔ R₂ x y)
    (h2 : Definable2 A R₂) : Definable2 A R₁ := by
  have heq : R₁ = R₂ := funext fun x => funext fun y => propext (h x y)
  rwa [heq]

theorem DefinableFun2.fst : DefinableFun2 A (fun x _ => x) :=
  ⟨0, Fin.elim0, eqFA (bvarA 0) (bvarA 2), fun x y z => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.snd : DefinableFun2 A (fun _ y => y) :=
  ⟨0, Fin.elim0, eqFA (bvarA 1) (bvarA 2), fun x y z => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.const (c : A) : DefinableFun2 A (fun _ _ => c) :=
  ⟨1, ![c], eqFA (bvarA 0) (bvarA 3), fun x y z => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.comp_left {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun2 A (fun x _ => f x) := by
  rcases hf with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 2) → Fin (k + 3) := fun i =>
    if h : i.val < k then ⟨i.val, by omega⟩
    else if h' : i.val = k then ⟨k, by omega⟩
    else ⟨k + 2, by omega⟩
  refine ⟨k, ps, reindex idx φ, fun x y z => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z ∘ idx = Fin.snoc (Fin.snoc ps x) z := by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx]
    by_cases h1' : i < k
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = k
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  rw [realize_reindex, hcomp, ← hφ x z]

theorem DefinableFun2.comp_right {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun2 A (fun _ y => f y) := by
  rcases hf with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 2) → Fin (k + 3) := fun i =>
    if h : i.val < k then ⟨i.val, by omega⟩
    else if h' : i.val = k then ⟨k + 1, by omega⟩
    else ⟨k + 2, by omega⟩
  refine ⟨k, ps, reindex idx φ, fun x y z => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z ∘ idx = Fin.snoc (Fin.snoc ps y) z := by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx]
    by_cases h1' : i < k
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = k
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  rw [realize_reindex, hcomp, ← hφ y z]

theorem DefinableFun2.app2 {g : A → A → A} {f₁ f₂ : A → A → A}
    (hg : DefinableFun2 A g) (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    DefinableFun2 A (fun x y => g (f₁ x y) (f₂ x y)) := by
  rcases hg with ⟨kg, psg, φg, hφg⟩
  rcases hf₁ with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hf₂ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kg + (k₁ + k₂)
  let ps : Fin K → A := appendVec psg (appendVec ps₁ ps₂)
  -- Vars: ps (0..K-1), x (K), y (K+1), z (K+2), z1 (K+3), z2 (K+4)
  let idx1 : Fin (k₁ + 3) → Fin (K + 5) := fun i =>
    if h : i.val < k₁ then ⟨kg + i.val, by omega⟩
    else if h1 : i.val = k₁ then ⟨K, by omega⟩
    else if h2 : i.val = k₁ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 3, by omega⟩
  let idx2 : Fin (k₂ + 3) → Fin (K + 5) := fun i =>
    if h : i.val < k₂ then ⟨kg + k₁ + i.val, by omega⟩
    else if h1 : i.val = k₂ then ⟨K, by omega⟩
    else if h2 : i.val = k₂ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 4, by omega⟩
  let idxG : Fin (kg + 3) → Fin (K + 5) := fun i =>
    if h : i.val < kg then ⟨i.val, by omega⟩
    else if h1 : i.val = kg then ⟨K + 3, by omega⟩
    else if h2 : i.val = kg + 1 then ⟨K + 4, by omega⟩
    else ⟨K + 2, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxG φg)), fun x y z => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₁ x) y) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₁ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₂ x) y) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₂ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_eq _ _ _ (by omega),
            snoc_eq _ _ _ (by omega)]
  have hG : ∀ z1 z2 : A,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z) z1) z2 ∘ idxG =
      Fin.snoc (Fin.snoc (Fin.snoc psg z1) z2) z := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxG, ps]
    by_cases h1' : i < kg
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kg
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kg + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxyz
    refine ⟨f₁ x y, f₂ x y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x y (f₁ x y)).mp rfl
    · rw [h2]; exact (hφ₂ x y (f₂ x y)).mp rfl
    · rw [hG]; exact (hφg (f₁ x y) (f₂ x y) z).mp hxyz
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzG⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hG] at hzG
    rw [(hφ₁ x y z1).mpr hz1, (hφ₂ x y z2).mpr hz2, (hφg z1 z2 z).mpr hzG]

theorem Definable2.app2 {R : A → A → Prop} {f₁ f₂ : A → A → A}
    (hR : Definable2 A R) (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    Definable2 A (fun x y => R (f₁ x y) (f₂ x y)) := by
  rcases hR with ⟨kr, psr, φr, hφr⟩
  rcases hf₁ with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hf₂ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kr + (k₁ + k₂)
  let ps : Fin K → A := appendVec psr (appendVec ps₁ ps₂)
  -- Vars: ps (0..K-1), x (K), y (K+1), z1 (K+2), z2 (K+3)
  let idx1 : Fin (k₁ + 3) → Fin (K + 4) := fun i =>
    if h : i.val < k₁ then ⟨kr + i.val, by omega⟩
    else if h1 : i.val = k₁ then ⟨K, by omega⟩
    else if h2 : i.val = k₁ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 3) → Fin (K + 4) := fun i =>
    if h : i.val < k₂ then ⟨kr + k₁ + i.val, by omega⟩
    else if h1 : i.val = k₂ then ⟨K, by omega⟩
    else if h2 : i.val = k₂ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 3, by omega⟩
  let idxR : Fin (kr + 2) → Fin (K + 4) := fun i =>
    if h : i.val < kr then ⟨i.val, by omega⟩
    else if h1 : i.val = kr then ⟨K + 2, by omega⟩
    else ⟨K + 3, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxR φr)), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₁ x) y) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₁ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₂ x) y) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₂ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_eq _ _ _ (by omega),
            snoc_eq _ _ _ (by omega)]
  have hR' : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idxR =
      Fin.snoc (Fin.snoc psr z1) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxR, ps]
    by_cases h1' : i < kr
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kr
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hrxy
    refine ⟨f₁ x y, f₂ x y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x y (f₁ x y)).mp rfl
    · rw [h2]; exact (hφ₂ x y (f₂ x y)).mp rfl
    · rw [hR']; exact (hφr (f₁ x y) (f₂ x y)).mp hrxy
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzr⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hR'] at hzr
    rw [(hφ₁ x y z1).mpr hz1, (hφ₂ x y z2).mpr hz2]
    exact (hφr z1 z2).mpr hzr

theorem Definable2.eq_fun2 {f₁ f₂ : A → A → A}
    (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    Definable2 A (fun x y => f₁ x y = f₂ x y) :=
  Definable2.app2 Definable2.eq_left_right hf₁ hf₂

theorem Definable2.comp_fun2 {P : A → Prop} {f : A → A → A}
    (hP : Definable1 A P) (hf : DefinableFun2 A f) :
    Definable2 A (fun x y => P (f x y)) :=
  Definable2.app2 (Definable2.of_left hP) hf hf

theorem DefinableFun2.swap_args {g : A → A → A} (hg : DefinableFun2 A g) :
    DefinableFun2 A (fun x y => g y x) :=
  DefinableFun2.app2 hg DefinableFun2.snd DefinableFun2.fst

end Definable2Combinators

end Turing.ModelMachine.Sigma1
