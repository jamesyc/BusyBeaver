/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.Arithmetic.MathlibDefinability
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Encoding

/-! Arithmetic coding in a first-order PA model, including Cantor pairing and Gödel’s β function. -/

@[expose] public section

namespace Turing.ModelMachine.Sigma1

open FirstOrder FirstOrder.Language

open ParameterVector

/-! ## Elementary `PA` Algebra, Ordering, and Least-Number Principle -/

section PAAlgebra

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_zero_add (x : A) : addA A (zeroA A) x = x := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.add_left (zeroA A)) DefinableFun1.id)
    (pa_add_zero hPA (zeroA A)) ?_ x
  intro y hy
  rw [pa_add_succ hPA, hy]

theorem pa_succ_add (x y : A) : addA A (succA A x) y = succA A (addA A x y) := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.add_left (succA A x))
      (DefinableFun1.succ.comp (DefinableFun1.add_left x)))
    (by rw [pa_add_zero hPA, pa_add_zero hPA]) ?_ y
  intro z hz
  rw [pa_add_succ hPA, hz, pa_add_succ hPA]

theorem pa_add_comm (x y : A) : addA A x y = addA A y x := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.add_right y) (DefinableFun1.add_left y))
    (by rw [pa_zero_add hPA, pa_add_zero hPA]) ?_ x
  intro z hz
  rw [pa_succ_add hPA, hz, pa_add_succ hPA]

theorem pa_add_assoc (x y z : A) : addA A (addA A x y) z = addA A x (addA A y z) := by
  refine pa_induction hPA
    (Definable1.eq_funs
      (DefinableFun1.add_left (addA A x y))
      (DefinableFun1.comp (DefinableFun1.add_left x) (DefinableFun1.add_left y)))
    (by rw [pa_add_zero hPA, pa_add_zero hPA]) ?_ z
  intro w hw
  rw [pa_add_succ hPA, pa_add_succ hPA, pa_add_succ hPA, hw]

theorem pa_add_right_cancel {x y z : A} (h : addA A x z = addA A y z) : x = y := by
  have hmain : ∀ w : A, addA A x w = addA A y w → x = y := by
    refine pa_induction hPA
      ((Definable1.eq_funs (DefinableFun1.add_left x) (DefinableFun1.add_left y)).imp
        (Definable1.const (x = y)))
      (fun h0 => by rwa [pa_add_zero hPA, pa_add_zero hPA] at h0) ?_
    intro w ih hw
    rw [pa_add_succ hPA, pa_add_succ hPA] at hw
    exact ih (pa_succ_inj hPA hw)
  exact hmain z h

theorem pa_add_left_cancel {x y z : A} (h : addA A x y = addA A x z) : y = z := by
  rw [pa_add_comm hPA x y, pa_add_comm hPA x z] at h
  exact pa_add_right_cancel hPA h

theorem pa_add_eq_zero_iff {x y : A} : addA A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A := by
  constructor
  · have hcases : ∀ w : A, w = zeroA A ∨ ∃ u : A, w = succA A u := by
      refine pa_induction hPA
        ((Definable1.eq_const_right DefinableFun1.id).or
          (Definable1.ex
            (Definable2.comp2 Definable2.eq_left_right DefinableFun1.id DefinableFun1.succ)))
        (Or.inl rfl) (fun w _ => Or.inr ⟨w, rfl⟩)
    intro hsum
    rcases hcases y with rfl | ⟨u, rfl⟩
    · rw [pa_add_zero hPA] at hsum; exact ⟨hsum, rfl⟩
    · rw [pa_add_succ hPA] at hsum; exact False.elim (pa_succ_ne_zero hPA _ hsum)
  · rintro ⟨rfl, rfl⟩; exact pa_add_zero hPA (zeroA A)

theorem pa_cases (x : A) : x = zeroA A ∨ ∃ y : A, x = succA A y := by
  refine pa_induction hPA
    ((Definable1.eq_const_right DefinableFun1.id).or
      (Definable1.ex
        (Definable2.comp2 Definable2.eq_left_right DefinableFun1.id DefinableFun1.succ)))
    (Or.inl rfl) (fun y _ => Or.inr ⟨y, rfl⟩) x

theorem pa_zero_mul (x : A) : mulA A (zeroA A) x = zeroA A := by
  refine pa_induction hPA
    (Definable1.eq_const_right (DefinableFun1.mul_left (zeroA A)))
    (pa_mul_zero hPA (zeroA A)) ?_ x
  intro y hy
  rw [pa_mul_succ hPA, hy, pa_add_zero hPA]

theorem pa_succ_mul (x y : A) : mulA A (succA A x) y = addA A (mulA A x y) y := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.mul_left (succA A x))
      (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.mul_left x) DefinableFun1.id))
    (by rw [pa_mul_zero hPA, pa_mul_zero hPA, pa_add_zero hPA]) ?_ y
  intro z hz
  rw [pa_mul_succ hPA, pa_mul_succ hPA, hz, pa_add_succ hPA, pa_add_succ hPA,
    pa_add_assoc hPA, pa_add_assoc hPA, pa_add_comm hPA z x]

theorem pa_mul_comm (x y : A) : mulA A x y = mulA A y x := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.mul_right y) (DefinableFun1.mul_left y))
    (by rw [pa_zero_mul hPA, pa_mul_zero hPA]) ?_ x
  intro z hz
  rw [pa_succ_mul hPA, hz, pa_mul_succ hPA]

theorem pa_mul_add (x y z : A) : mulA A x (addA A y z) = addA A (mulA A x y) (mulA A x z) := by
  refine pa_induction hPA
    (Definable1.eq_funs
      (DefinableFun1.comp (DefinableFun1.mul_left x) (DefinableFun1.add_left y))
      (DefinableFun1.comp (DefinableFun1.add_left (mulA A x y)) (DefinableFun1.mul_left x)))
    (by rw [pa_add_zero hPA, pa_mul_zero hPA, pa_add_zero hPA]) ?_ z
  intro w hw
  rw [pa_add_succ hPA, pa_mul_succ hPA, hw, pa_mul_succ hPA, pa_add_assoc hPA]

theorem pa_add_mul (x y z : A) : mulA A (addA A x y) z = addA A (mulA A x z) (mulA A y z) := by
  rw [pa_mul_comm hPA, pa_mul_add hPA, pa_mul_comm hPA x z, pa_mul_comm hPA y z]

theorem pa_mul_assoc (x y z : A) : mulA A (mulA A x y) z = mulA A x (mulA A y z) := by
  refine pa_induction hPA
    (Definable1.eq_funs
      (DefinableFun1.mul_left (mulA A x y))
      (DefinableFun1.comp (DefinableFun1.mul_left x) (DefinableFun1.mul_left y)))
    (by rw [pa_mul_zero hPA, pa_mul_zero hPA, pa_mul_zero hPA]) ?_ z
  intro w hw
  rw [pa_mul_succ hPA, pa_mul_succ hPA, pa_mul_add hPA, hw]

theorem pa_mul_eq_zero_iff {x y : A} : mulA A x y = zeroA A ↔ x = zeroA A ∨ y = zeroA A := by
  constructor
  · intro h
    rcases pa_cases hPA y with rfl | ⟨u, rfl⟩
    · exact Or.inr rfl
    · rw [pa_mul_succ hPA] at h
      exact Or.inl ((pa_add_eq_zero_iff hPA).mp h).2
  · rintro (rfl | rfl)
    · exact pa_zero_mul hPA y
    · exact pa_mul_zero hPA x

/-! ### Order Properties (`leA`, `ltA`), Strong Induction, and Least-Number Principle -/

theorem pa_le_refl (x : A) : leA A x x := ⟨zeroA A, pa_add_zero hPA x⟩
theorem pa_zero_le (x : A) : leA A (zeroA A) x := ⟨x, pa_zero_add hPA x⟩

theorem pa_le_trans {x y z : A} (h1 : leA A x y) (h2 : leA A y z) : leA A x z := by
  rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, (pa_add_assoc hPA x a b).symm⟩

theorem pa_le_antisymm {x y : A} (h1 : leA A x y) (h2 : leA A y x) : x = y := by
  rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, hb⟩
  rw [pa_add_assoc hPA] at hb
  have h0 : addA A x (addA A a b) = addA A x (zeroA A) := hb.trans (pa_add_zero hPA x).symm
  have hab := (pa_add_eq_zero_iff hPA).mp (pa_add_left_cancel hPA h0)
  rw [hab.1, pa_add_zero hPA]

theorem pa_lt_iff_le_and_ne {x y : A} : ltA A x y ↔ leA A x y ∧ x ≠ y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨succA A z, rfl⟩, fun h => ?_⟩
    have h0 : addA A x (succA A z) = addA A x (zeroA A) := h.symm.trans (pa_add_zero hPA x).symm
    exact pa_succ_ne_zero hPA z (pa_add_left_cancel hPA h0)
  · rintro ⟨⟨z, rfl⟩, hne⟩
    rcases pa_cases hPA z with rfl | ⟨u, rfl⟩
    · exact False.elim (hne (pa_add_zero hPA x).symm)
    · exact ⟨u, rfl⟩

theorem pa_lt_succ_iff_le {x y : A} : ltA A x (succA A y) ↔ leA A x y := by
  constructor
  · rintro ⟨z, hz⟩
    rw [pa_add_succ hPA] at hz
    exact ⟨z, pa_succ_inj hPA hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, pa_add_succ hPA x z⟩

theorem pa_le_succ_iff_le_or_eq {x y : A} : leA A x (succA A y) ↔ leA A x y ∨ x = succA A y := by
  constructor
  · rintro ⟨z, hz⟩
    rcases pa_cases hPA z with rfl | ⟨u, rfl⟩
    · rw [pa_add_zero hPA] at hz; exact Or.inr hz
    · rw [pa_add_succ hPA] at hz; exact Or.inl ⟨u, pa_succ_inj hPA hz⟩
  · rintro (⟨z, rfl⟩ | rfl)
    · exact ⟨succA A z, pa_add_succ hPA x z⟩
    · exact pa_le_refl hPA _

theorem pa_not_lt_zero (x : A) : ¬ ltA A x (zeroA A) := by
  rintro ⟨z, hz⟩
  rw [pa_add_succ hPA] at hz
  exact pa_succ_ne_zero hPA _ hz

theorem pa_lt_trans {x y z : A} (h1 : ltA A x y) (h2 : ltA A y z) : ltA A x z := by
  rw [pa_lt_iff_le_and_ne hPA] at h1 h2 ⊢
  refine ⟨pa_le_trans hPA h1.1 h2.1, fun heq => h1.2 ?_⟩
  subst heq
  exact pa_le_antisymm hPA h1.1 h2.1

theorem pa_lt_irrefl (x : A) : ¬ ltA A x x := fun h =>
  ((pa_lt_iff_le_and_ne hPA).mp h).2 rfl

theorem pa_le_total (x y : A) : leA A x y ∨ leA A y x := by
  refine pa_induction hPA
    ((Definable1.le_funs DefinableFun1.id (DefinableFun1.const y)).or
      (Definable1.le_funs (DefinableFun1.const y) DefinableFun1.id))
    (Or.inl (pa_zero_le hPA y)) ?_ x
  rintro z (⟨a, rfl⟩ | hle)
  · rcases pa_cases hPA a with rfl | ⟨u, rfl⟩
    · rw [pa_add_zero hPA]; exact Or.inr ⟨succA A (zeroA A), (pa_add_succ hPA z (zeroA A)).trans
        (by rw [pa_add_zero hPA])⟩
    · exact Or.inl ⟨u, by rw [pa_succ_add hPA, ← pa_add_succ hPA]⟩
  · exact Or.inr (pa_le_trans hPA hle ⟨succA A (zeroA A), by rw [pa_add_succ hPA, pa_add_zero hPA]⟩)

theorem pa_lt_trichotomy (x y : A) : ltA A x y ∨ x = y ∨ ltA A y x := by
  rcases pa_le_total hPA x y with h1 | h2
  · by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ((pa_lt_iff_le_and_ne hPA).mpr ⟨h1, heq⟩)
  · by_cases heq : y = x
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ((pa_lt_iff_le_and_ne hPA).mpr ⟨h2, heq⟩))

theorem pa_lt_add_right {x y : A} (z : A) (h : ltA A x y) : ltA A (addA A x z) (addA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨w, by rw [pa_add_assoc hPA, pa_add_comm hPA z (succA A w), ← pa_add_assoc hPA]⟩

theorem pa_le_mul_right {x y : A} (z : A) (h : leA A x y) : leA A (mulA A x z) (mulA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨mulA A w z, (pa_add_mul hPA x w z).symm⟩

theorem pa_strong_induction {P : A → Prop} (hP : Definable1 A P)
    (hind : ∀ x : A, (∀ y : A, ltA A y x → P y) → P x) : ∀ x : A, P x := by
  let Q : A → Prop := fun b => ∀ y : A, ltA A y b → P y
  have hQ : Definable1 A Q :=
    Definable1.all ((Definable2.lt.swap).imp (Definable2.of_right hP))
  have hQall : ∀ b : A, Q b := by
    refine pa_induction hPA hQ (fun y hy => False.elim (pa_not_lt_zero hPA y hy)) ?_
    intro b hb y hy
    have hle : leA A y b := (pa_lt_succ_iff_le hPA).mp hy
    by_cases hyb : y = b
    · subst hyb; exact hind y hb
    · exact hb y ((pa_lt_iff_le_and_ne hPA).mpr ⟨hle, hyb⟩)
  intro x
  exact hind x (hQall x)

theorem pa_least_number {P : A → Prop} (hP : Definable1 A P) (hne : ∃ x : A, P x) :
    ∃ x : A, P x ∧ ∀ y : A, ltA A y x → ¬ P y := by
  by_contra hno
  push Not at hno
  have hnot : ∀ x : A, ¬ P x := by
    refine pa_strong_induction hPA hP.not fun x ih hx => ?_
    rcases hno x hx with ⟨y, hyx, hy⟩
    exact ih y hyx hy
  rcases hne with ⟨x, hx⟩
  exact hnot x hx

omit hPA in theorem pa_ofNat_zero : ofNatA A 0 = zeroA A := rfl
omit hPA in theorem pa_ofNat_succ (n : ℕ) : ofNatA A (n + 1) = succA A (ofNatA A n) := rfl

theorem pa_ofNat_add (m n : ℕ) : addA A (ofNatA A m) (ofNatA A n) = ofNatA A (m + n) := by
  induction n with
  | zero => exact pa_add_zero hPA (ofNatA A m)
  | succ n ih => rw [pa_ofNat_succ, pa_add_succ hPA, ih]; rfl

theorem pa_ofNat_mul (m n : ℕ) : mulA A (ofNatA A m) (ofNatA A n) = ofNatA A (m * n) := by
  induction n with
  | zero => exact pa_mul_zero hPA (ofNatA A m)
  | succ n ih =>
    rw [pa_ofNat_succ, pa_mul_succ hPA, ih, pa_ofNat_add hPA, Nat.mul_succ]

theorem pa_ofNat_inj {m n : ℕ} (h : ofNatA A m = ofNatA A n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => exact False.elim (pa_succ_ne_zero hPA _ h.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (pa_succ_ne_zero hPA _ h)
    | succ k => exact congrArg Nat.succ (ih (pa_succ_inj hPA h))

theorem pa_ofNat_lt_iff {m n : ℕ} : ltA A (ofNatA A m) (ofNatA A n) ↔ m < n := by
  constructor
  · intro h
    by_contra hge
    have hle : n ≤ m := Nat.le_of_not_lt hge
    rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    rw [← pa_ofNat_add hPA] at h
    rcases h with ⟨z, hz⟩
    rw [pa_add_assoc hPA] at hz
    have h0 : addA A (ofNatA A n) (addA A (ofNatA A d) (succA A z)) =
        addA A (ofNatA A n) (zeroA A) := hz.trans (pa_add_zero hPA _).symm
    have h1 := (pa_add_eq_zero_iff hPA).mp (pa_add_left_cancel hPA h0)
    exact pa_succ_ne_zero hPA z h1.2
  · intro hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    refine ⟨ofNatA A d, ?_⟩
    rw [← pa_ofNat_succ, pa_ofNat_add hPA]
    have heq : m + (d + 1) = n := by omega
    rw [heq]

theorem pa_lt_ofNat_cases {x : A} {n : ℕ} (h : ltA A x (ofNatA A n)) :
    ∃ k : ℕ, k < n ∧ x = ofNatA A k := by
  induction n with
  | zero => exact False.elim (pa_not_lt_zero hPA x h)
  | succ n ih =>
    rw [pa_ofNat_succ, pa_lt_succ_iff_le hPA] at h
    by_cases heq : x = ofNatA A n
    · exact ⟨n, Nat.lt_succ_self n, heq⟩
    · rcases ih ((pa_lt_iff_le_and_ne hPA).mpr ⟨h, heq⟩) with ⟨k, hk, rfl⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

end PAAlgebra

/-! ## Euclidean Division, Cantor Pairing, and Gödel’s β Function -/

section DivPairBeta

/-- Relational specification of Euclidean division `a = b * q + r ∧ r < b` (with `q = 0, r = a` for
`b = 0`). -/
def divModSpec (A : Type) [L_arith.Structure A] (a b q r : A) : Prop :=
  (b = zeroA A ∧ q = zeroA A ∧ r = a) ∨
  (b ≠ zeroA A ∧ a = addA A (mulA A b q) r ∧ ltA A r b)

section DivModPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_one_le_of_ne_zero {x : A} (hx : x ≠ zeroA A) : leA A (ofNatA A 1) x := by
  rcases pa_cases hPA x with rfl | ⟨u, rfl⟩
  · exact False.elim (hx rfl)
  · exact ⟨u, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]⟩

private theorem pa_le_mul_of_ne_zero {x y : A} (hy : y ≠ zeroA A) : leA A x (mulA A y x) := by
  have h1 := pa_one_le_of_ne_zero hPA hy
  have h2 := pa_le_mul_right hPA x h1
  rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA] at h2
  exact h2

theorem pa_divMod_exists (a b : A) : ∃ q r : A, divModSpec A a b q r := by
  classical
  by_cases hb : b = zeroA A
  · exact ⟨zeroA A, a, Or.inl ⟨hb, rfl, rfl⟩⟩
  · let P : A → Prop := fun q => ltA A a (mulA A b (succA A q))
    have hP : Definable1 A P :=
      Definable1.lt_funs (DefinableFun1.const a)
        (DefinableFun1.comp (DefinableFun1.mul_left b) DefinableFun1.succ)
    have hex : ∃ q : A, P q := by
      refine ⟨a, ?_⟩
      have h1 : ltA A a (succA A a) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
      have h2 : leA A (succA A a) (mulA A b (succA A a)) := pa_le_mul_of_ne_zero hPA hb
      rcases (pa_lt_iff_le_and_ne hPA).mp h1 with ⟨hle, hne⟩
      have hle' := pa_le_trans hPA hle h2
      refine (pa_lt_iff_le_and_ne hPA).mpr ⟨hle', fun heq => hne ?_⟩
      rw [← heq] at h2; exact pa_le_antisymm hPA hle h2
    rcases pa_least_number hPA hP hex with ⟨q, hq, hmin⟩
    have hle : leA A (mulA A b q) a := by
      rcases pa_cases hPA q with rfl | ⟨q₀, rfl⟩
      · rw [pa_mul_zero hPA]; exact pa_zero_le hPA a
      · have hnot : ¬ ltA A a (mulA A b (succA A q₀)) :=
          hmin q₀ ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
        rcases pa_le_total hPA (mulA A b (succA A q₀)) a with hle' | hlt'
        · exact hle'
        · by_cases heq : a = mulA A b (succA A q₀)
          · exact heq ▸ pa_le_refl hPA _
          · exact False.elim (hnot ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt', heq⟩))
    rcases hle with ⟨r, hr⟩
    refine ⟨q, r, Or.inr ⟨hb, hr.symm, ?_⟩⟩
    dsimp only [P] at hq; rw [← hr, pa_mul_succ hPA] at hq
    rcases hq with ⟨w, hw⟩
    rw [pa_add_assoc hPA] at hw
    have hw' := pa_add_left_cancel hPA hw
    exact ⟨w, hw'⟩

private theorem pa_lt_of_lt_of_le {x y z : A} (hxy : ltA A x y) (hyz : leA A y z) : ltA A x z := by
  rcases hxy with ⟨d, hd⟩
  rcases hyz with ⟨e, he⟩
  refine ⟨addA A d e, ?_⟩
  rw [← he, ← hd, pa_add_assoc hPA, pa_succ_add hPA, pa_add_succ hPA]

theorem pa_divMod_uniq {a b q₁ r₁ q₂ r₂ : A}
    (h1 : divModSpec A a b q₁ r₁) (h2 : divModSpec A a b q₂ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hlt_contra : ∀ {x₁ y₁ x₂ y₂ : A},
      a = addA A (mulA A b x₁) y₁ → ltA A y₁ b →
      a = addA A (mulA A b x₂) y₂ → ltA A x₁ x₂ → False := by
    intro x₁ y₁ x₂ y₂ he1 hy1 he2 ⟨d, hd⟩
    have hle1 : leA A (succA A x₁) x₂ :=
      ⟨d, by rw [← hd, pa_add_succ hPA, ← pa_succ_add hPA]⟩
    have hmul : leA A (mulA A b (succA A x₁)) (mulA A b x₂) := by
      rw [pa_mul_comm hPA b (succA A x₁), pa_mul_comm hPA b x₂]
      exact pa_le_mul_right hPA b hle1
    have hlt1 : ltA A a (mulA A b (succA A x₁)) := by
      rcases hy1 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [he1, pa_mul_succ hPA, pa_add_assoc hPA, hw]
    have hle2 : leA A (mulA A b x₂) a := ⟨y₂, he2.symm⟩
    have hself : ltA A a a :=
      pa_lt_of_lt_of_le hPA hlt1 (pa_le_trans hPA hmul hle2)
    exact pa_lt_irrefl hPA a hself
  rcases h1 with ⟨hb, rfl, rfl⟩ | ⟨hb, heq1, hr1⟩
  · rcases h2 with ⟨_, rfl, rfl⟩ | ⟨hb2, _⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hb2 hb)
  · rcases h2 with ⟨hb2, _⟩ | ⟨_, heq2, hr2⟩
    · exact False.elim (hb hb2)
    · have hq : q₁ = q₂ := by
        rcases pa_lt_trichotomy hPA q₁ q₂ with hlt | rfl | hgt
        · exact False.elim (hlt_contra heq1 hr1 heq2 hlt)
        · rfl
        · exact False.elim (hlt_contra heq2 hr2 heq1 hgt)
      subst hq
      have hr : addA A (mulA A b q₁) r₁ = addA A (mulA A b q₁) r₂ := heq1.symm.trans heq2
      exact ⟨rfl, pa_add_left_cancel hPA hr⟩

end DivModPA

section ClassicalOps

open Classical in
/-- Truncated Euclidean quotient in any `L_arith`-structure (`0` when `b = 0`). -/
noncomputable def divA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ q r : A, divModSpec A a b q r then Classical.choose h else zeroA A

open Classical in
/-- Truncated Euclidean remainder in any `L_arith`-structure (`a` when `b = 0`). -/
noncomputable def modA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ q r : A,
    divModSpec A a b q r then Classical.choose (Classical.choose_spec h) else zeroA A

open Classical in
/-- Truncated subtraction in any `L_arith`-structure (`a - b`, or `0` if `a < b`). -/
noncomputable def subA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ d : A, addA A b d = a then Classical.choose h else zeroA A

end ClassicalOps

/-- Divisibility relation `d ∣ x` in any `L_arith`-structure. -/
def dvdA (A : Type) [L_arith.Structure A] (d x : A) : Prop :=
  ∃ q : A, mulA A d q = x

/-- Coprimality `gcd(x, y) = 1` in any `L_arith`-structure. -/
def coprimeA (A : Type) [L_arith.Structure A] (x y : A) : Prop :=
  ∀ d : A, dvdA A d x → dvdA A d y → d = ofNatA A 1

section DivModOps

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_divModSpec_div_mod (a b : A) : divModSpec A a b (divA A a b) (modA A a b) := by
  have hex : ∃ q r : A, divModSpec A a b q r := pa_divMod_exists hPA a b
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  simpa only [divA, modA, dite_eq_left hex] using hspec

theorem pa_divMod_of_spec {a b q r : A} (h : divModSpec A a b q r) :
    divA A a b = q ∧ modA A a b = r :=
  pa_divMod_uniq hPA (pa_divModSpec_div_mod hPA a b) h

theorem pa_div_zero (a : A) : divA A a (zeroA A) = zeroA A :=
  (pa_divMod_of_spec hPA (Or.inl ⟨rfl, rfl, rfl⟩)).1

theorem pa_mod_zero (a : A) : modA A a (zeroA A) = a :=
  (pa_divMod_of_spec hPA (Or.inl ⟨rfl, rfl, rfl⟩)).2

theorem pa_div_add_mod (a b : A) (hb : b ≠ zeroA A) :
    a = addA A (mulA A b (divA A a b)) (modA A a b) := by
  rcases pa_divModSpec_div_mod hPA a b with ⟨hb0, _⟩ | ⟨_, heq, _⟩
  · exact False.elim (hb hb0)
  · exact heq

theorem pa_mod_lt (a b : A) (hb : b ≠ zeroA A) : ltA A (modA A a b) b := by
  rcases pa_divModSpec_div_mod hPA a b with ⟨hb0, _⟩ | ⟨_, _, hlt⟩
  · exact False.elim (hb hb0)
  · exact hlt

theorem pa_div_mul_cancel_left {q b : A} (hb : b ≠ zeroA A) :
    divA A (mulA A b q) b = q :=
  (pa_divMod_of_spec hPA (Or.inr ⟨hb, (pa_add_zero hPA _).symm,
    (by
      rcases pa_cases hPA b with rfl | ⟨b', rfl⟩
      · exact False.elim (hb rfl)
      · exact ⟨b', pa_zero_add hPA _⟩)⟩)).1

theorem pa_div_eq_of_eq_mul_add {a b q r : A} (hb : b ≠ zeroA A)
    (heq : a = addA A (mulA A b q) r) (hr : ltA A r b) :
    divA A a b = q ∧ modA A a b = r :=
  pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, hr⟩)

theorem pa_mod_le (a b : A) : leA A (modA A a b) a := by
  by_cases hb : b = zeroA A
  · subst hb; rw [pa_mod_zero hPA]; exact pa_le_refl hPA a
  · exact ⟨mulA A b (divA A a b), by rw [pa_add_comm hPA, ← pa_div_add_mod hPA a b hb]⟩

omit hPA in theorem pa_add_sub_of_le {a b : A} (h : leA A b a) : addA A b (subA A a b) = a := by
  have hex : ∃ d : A, addA A b d = a := h
  simpa only [subA, dite_eq_left hex] using Classical.choose_spec hex

theorem pa_sub_eq_of_add_eq {a b d : A} (h : addA A b d = a) : subA A a b = d := by
  have h1 := pa_add_sub_of_le ⟨d, h⟩
  exact pa_add_left_cancel hPA (h1.trans h.symm)

theorem pa_sub_add_cancel (a b : A) : subA A (addA A a b) a = b :=
  pa_sub_eq_of_add_eq hPA rfl

theorem pa_sub_lt_self {a b : A} (hba : leA A b a) (hb0 : ltA A (zeroA A) b) :
    ltA A (subA A a b) a := by
  rcases hb0 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have h1 : succA A u = b := by rw [← hu, pa_zero_add hPA]
  rw [h1, pa_add_comm hPA]
  exact pa_add_sub_of_le hba

theorem pa_dvd_refl (x : A) :
    dvdA A x x := ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA,
    pa_mul_zero hPA, pa_zero_add hPA]⟩

theorem pa_dvd_trans {x y z : A} (h1 : dvdA A x y) (h2 : dvdA A y z) : dvdA A x z := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨mulA A q1 q2, (pa_mul_assoc hPA x q1 q2).symm⟩

theorem pa_dvd_mul_left (d x y : A) (h : dvdA A d x) : dvdA A d (mulA A x y) := by
  rcases h with ⟨q, rfl⟩
  exact ⟨mulA A q y, (pa_mul_assoc hPA d q y).symm⟩

theorem pa_dvd_mul_right (d x y : A) (h : dvdA A d y) : dvdA A d (mulA A x y) := by
  rw [pa_mul_comm hPA]
  exact pa_dvd_mul_left hPA d y x h

theorem pa_dvd_add_cancel {d x y : A} (hx : dvdA A d x) (hxy : dvdA A d (addA A x y)) :
    dvdA A d y := by
  by_cases hd : d = zeroA A
  · subst hd
    rcases hx with ⟨q1, hq1⟩; rw [pa_zero_mul hPA] at hq1
    rcases hxy with ⟨q2, hq2⟩; rw [pa_zero_mul hPA] at hq2
    rw [← hq1, pa_zero_add hPA] at hq2
    exact ⟨zeroA A, by rw [pa_zero_mul hPA, hq2]⟩
  · rcases hx with ⟨q1, rfl⟩
    rcases hxy with ⟨q2, hq2⟩
    have hle : leA A q1 q2 := by
      rcases pa_le_total hPA q1 q2 with h | h
      · exact h
      · rcases h with ⟨e, he⟩
        rw [← he, pa_mul_add hPA, pa_add_assoc hPA] at hq2
        have h0 := pa_add_left_cancel hPA (hq2.symm.trans (pa_add_zero hPA _).symm)
        have he0 := (pa_add_eq_zero_iff hPA).mp h0
        have heq0 : mulA A d e = zeroA A := he0.1
        rcases (pa_mul_eq_zero_iff hPA).mp heq0 with hdz | hez
        · exact False.elim (hd hdz)
        · subst hez; rw [pa_add_zero hPA] at he; rw [he]; exact pa_le_refl hPA _
    rcases hle with ⟨k, rfl⟩
    rw [pa_mul_add hPA] at hq2
    exact ⟨k, pa_add_left_cancel hPA hq2⟩

theorem pa_dvd_one_iff {d : A} : dvdA A d (ofNatA A 1) ↔ d = ofNatA A 1 := by
  constructor
  · rintro ⟨q, hq⟩
    rcases pa_cases hPA d with rfl | ⟨d0, rfl⟩
    · rw [pa_zero_mul hPA] at hq; exact False.elim (pa_succ_ne_zero hPA _ hq.symm)
    · rcases pa_cases hPA q with rfl | ⟨q0, rfl⟩
      · rw [pa_mul_zero hPA] at hq; exact False.elim (pa_succ_ne_zero hPA _ hq.symm)
      · rw [pa_mul_succ hPA, pa_add_succ hPA] at hq
        have h0 := pa_succ_inj hPA hq
        have h0' := (pa_add_eq_zero_iff hPA).mp h0
        rw [h0'.2]; rfl
  · rintro rfl; exact pa_dvd_refl hPA _

theorem pa_mod_eq_of_lt {a b : A} (h : ltA A a b) : modA A a b = a := by
  have hb : b ≠ zeroA A := fun hb0 => pa_not_lt_zero hPA a (hb0 ▸ h)
  exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, by rw [pa_mul_zero hPA, pa_zero_add hPA], h⟩)).2

theorem pa_mod_add_mul_right (a k b : A) : modA A (addA A a (mulA A k b)) b = modA A a b := by
  by_cases hb : b = zeroA A
  · subst hb; simp [pa_mod_zero hPA, pa_mul_zero hPA, pa_add_zero hPA]
  · have hspec := pa_div_add_mod hPA a b hb
    have hlt := pa_mod_lt hPA a b hb
    refine (pa_divMod_of_spec hPA (q := addA A (divA A a b) k) (r := modA A a b) (Or.inr ⟨hb, ?_,
      hlt⟩)).2
    calc addA A a (mulA A k b)
        = addA A (addA A (mulA A b (divA A a b)) (modA A a b)) (mulA A b k) := by
            rw [← hspec, pa_mul_comm hPA k b]
      _ = addA A (addA A (mulA A b (divA A a b)) (mulA A b k)) (modA A a b) := by
            rw [pa_add_assoc hPA, pa_add_comm hPA (modA A a b), ← pa_add_assoc hPA]
      _ = addA A (mulA A b (addA A (divA A a b) k)) (modA A a b) := by
            rw [pa_mul_add hPA]

theorem pa_definableFun2_div : DefinableFun2 A (divA A) := by
  -- Vars: x (0 = a), y (1 = b), z (2 = q)
  let φZero : L_arith.BoundedFormula Empty 3 :=
    eqFA (bvarA 1) tZero ⊓ eqFA (bvarA 2) tZero
  let φPos : L_arith.BoundedFormula Empty 3 :=
    (eqFA (bvarA 1) tZero).not ⊓
      BoundedFormula.ex
        (eqFA (bvarA 0) (tAdd (tMul (bvarA 1) (bvarA 2)) (bvarA 3)) ⊓
          BoundedFormula.ex (eqFA (tAdd (bvarA 3) (tSucc (bvarA 4))) (bvarA 1)))
  refine ⟨0, Fin.elim0, φZero ⊔ φPos, fun a b q => ?_⟩
  simp only [φZero, φPos, eqFA, bvarA, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr,
    snoc_apply']
  constructor
  · intro hq
    subst hq
    rcases pa_divModSpec_div_mod hPA a b with ⟨hb, hq0, _⟩ | ⟨hb, heq, r, hr⟩
    · left; exact ⟨hb, hq0⟩
    · right; exact ⟨hb, modA A a b, heq, r, hr⟩
  · rintro (⟨hb, hq0⟩ | ⟨hb, r, heq, w, hw⟩)
    · exact (pa_divMod_of_spec hPA (Or.inl ⟨hb, hq0, rfl⟩)).1
    · exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, ⟨w, hw⟩⟩)).1

theorem pa_definableFun2_mod : DefinableFun2 A (modA A) := by
  -- Vars: x (0 = a), y (1 = b), z (2 = r)
  let φZero : L_arith.BoundedFormula Empty 3 :=
    eqFA (bvarA 1) tZero ⊓ eqFA (bvarA 2) (bvarA 0)
  let φPos : L_arith.BoundedFormula Empty 3 :=
    (eqFA (bvarA 1) tZero).not ⊓
      BoundedFormula.ex
        (eqFA (bvarA 0) (tAdd (tMul (bvarA 1) (bvarA 3)) (bvarA 2)) ⊓
          BoundedFormula.ex (eqFA (tAdd (bvarA 2) (tSucc (bvarA 4))) (bvarA 1)))
  refine ⟨0, Fin.elim0, φZero ⊔ φPos, fun a b r => ?_⟩
  simp only [φZero, φPos, eqFA, bvarA, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr,
    snoc_apply']
  constructor
  · intro hr
    subst hr
    rcases pa_divModSpec_div_mod hPA a b with ⟨hb, _, hr0⟩ | ⟨hb, heq, w, hw⟩
    · left; exact ⟨hb, hr0⟩
    · right; exact ⟨hb, divA A a b, heq, w, hw⟩
  · rintro (⟨hb, hr0⟩ | ⟨hb, q, heq, w, hw⟩)
    · exact (pa_divMod_of_spec hPA (Or.inl ⟨hb, rfl, hr0⟩)).2
    · exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, ⟨w, hw⟩⟩)).2

theorem pa_definableFun2_sub : DefinableFun2 A (subA A) := by
  -- Vars: 0 = a, 1 = b, 2 = d
  let φ : L_arith.BoundedFormula Empty 3 :=
    (eqFA (tAdd (bvarA 1) (bvarA 2)) (bvarA 0)) ⊔
    ((BoundedFormula.ex (eqFA (tAdd (bvarA 1) (bvarA 3)) (bvarA 0))).not ⊓ eqFA (bvarA 2) tZero)
  refine ⟨0, Fin.elim0, φ, fun a b d => ?_⟩
  simp only [φ, eqFA, bvarA, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_var, realize_tZero, realize_tAdd, Sum.elim_inr]
  have hv0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d : Fin 3 → A) 0 = a := by
    dsimp [Fin.snoc]
  have hv1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d : Fin 3 → A) 1 = b := by
    dsimp [Fin.snoc]
  have hv2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d : Fin 3 → A) 2 = d := by
    dsimp [Fin.snoc]
  have hw0 : ∀ w : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d) w : Fin 4 → A) 0 = a :=
    fun _ => by dsimp [Fin.snoc]
  have hw1 : ∀ w : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d) w : Fin 4 → A) 1 = b :=
    fun _ => by dsimp [Fin.snoc]
  have hw3 : ∀ w : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d) w : Fin 4 → A) 3 = w :=
    fun _ => by dsimp [Fin.snoc]
  simp only [hv0, hv1, hv2, hw0, hw1, hw3]
  constructor
  · intro hd
    subst hd
    by_cases hex : ∃ w : A, addA A b w = a
    · left; exact pa_add_sub_of_le hex
    · right; refine ⟨hex, ?_⟩; simp [subA, dite_eq_right hex]
  · rintro (heq | ⟨hno, hd0⟩)
    · exact pa_sub_eq_of_add_eq hPA heq
    · rw [subA, dite_eq_right hno, hd0]

omit hPA in theorem pa_definable2_dvd : Definable2 A (dvdA A) :=
  ⟨0, Fin.elim0, BoundedFormula.ex (eqFA (tMul (bvarA 0) (bvarA 2)) (bvarA 1)),
    fun d x => by
      simp only [dvdA, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        Term.realize_var, realize_tMul, Sum.elim_inr]
      have hv0 : ∀ q : A, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) d) x) q : Fin 3 →
        A) 0 = d := fun _ => by dsimp [Fin.snoc]
      have hv1 : ∀ q : A, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) d) x) q : Fin 3 →
        A) 1 = x := fun _ => by dsimp [Fin.snoc]
      have hv2 : ∀ q : A, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) d) x) q : Fin 3 →
        A) 2 = q := fun _ => by dsimp [Fin.snoc]
      simp only [hv0, hv1, hv2]⟩

end DivModOps

/-! ### Triangular Numbers and Cantor Pairing -/

section ClassicalCantor

/-- Triangular number `n * (n + 1) / 2` in any `L_arith`-structure. -/
noncomputable def triA (A : Type) [L_arith.Structure A] (n : A) : A :=
  divA A (mulA A n (succA A n)) (ofNatA A 2)

/-- Cantor pairing `cPairA A x y = tri (x + y) + x`. -/
noncomputable def cPairA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (triA A (addA A x y)) x

open Classical in
/-- Cantor unpairing `(x, y)` in any `L_arith`-structure. -/
noncomputable def cUnpairA (A : Type) [L_arith.Structure A] (z : A) : A × A :=
  let s : A :=
    if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
        ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
    then Classical.choose h else zeroA A
  let x := subA A z (triA A s)
  (x, subA A s x)

noncomputable def cFstA (A : Type) [L_arith.Structure A] (z : A) : A := (cUnpairA A z).1
noncomputable def cSndA (A : Type) [L_arith.Structure A] (z : A) : A := (cUnpairA A z).2

end ClassicalCantor

section CantorPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_tri : DefinableFun1 A (triA A) :=
  DefinableFun1.app2 (pa_definableFun2_div hPA)
    (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.id DefinableFun1.succ)
    (DefinableFun1.const (ofNatA A 2))

theorem pa_definableFun2_cPair : DefinableFun2 A (cPairA A) := by
  -- Define `(x, y, z) ↦ z = tri (x + y) + x` via
  -- `∃ sum tr, x + y = sum ∧ φt sum tr ∧ z = tr + x`.
  -- Variables: `pst` (0..kt-1), `x` (kt), `y` (kt+1), `z` (kt+2), `sum` (kt+3), `tr` (kt+4).
  rcases pa_definableFun1_tri hPA with ⟨kt, pst, φt, hφt⟩
  let idxT2 : Fin (kt + 2) → Fin (kt + 5) := fun i =>
    if h : i.val < kt then ⟨i.val, by omega⟩
    else if h' : i.val = kt then ⟨kt + 3, by omega⟩
    else ⟨kt + 4, by omega⟩
  refine ⟨kt, pst, BoundedFormula.ex (BoundedFormula.ex
    (eqFA (tAdd (bvarA ⟨kt, by omega⟩) (bvarA ⟨kt + 1, by omega⟩)) (bvarA ⟨kt + 3, by omega⟩) ⊓
     reindex idxT2 φt ⊓
     eqFA (bvarA ⟨kt + 2, by omega⟩) (tAdd (bvarA ⟨kt + 4, by omega⟩) (bvarA ⟨kt, by omega⟩)))),
    fun x y z => ?_⟩
  simp only [eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    BoundedFormula.realize_bdEqual, Term.realize_var, realize_tAdd, Sum.elim_inr]
  have hcomp : ∀ s tr : A,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr ∘ idxT2 =
        Fin.snoc (Fin.snoc pst s) tr := fun s tr => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxT2]
    by_cases h1' : i < kt
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = kt
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h0 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt, by omega⟩ = x :=
    fun s tr => by
      rw [snoc_lt (n := kt + 4) _ _ kt (by omega), snoc_lt (n := kt + 3) _ _ kt (by omega),
        snoc_lt (n := kt + 2) _ _ kt (by omega), snoc_lt (n := kt + 1) _ _ kt (by omega),
        snoc_eq (n := kt) _ _ kt rfl]
  have h1 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 1, by omega⟩ = y :=
    fun s tr => by
      rw [snoc_lt (n := kt + 4) _ _ (kt + 1) (by omega),
        snoc_lt (n := kt + 3) _ _ (kt + 1) (by omega),
        snoc_lt (n := kt + 2) _ _ (kt + 1) (by omega), snoc_eq (n := kt + 1) _ _ (kt + 1) rfl]
  have h2 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 2, by omega⟩ = z :=
    fun s tr => by
      rw [snoc_lt (n := kt + 4) _ _ (kt + 2) (by omega),
        snoc_lt (n := kt + 3) _ _ (kt + 2) (by omega),
        snoc_eq (n := kt + 2) _ _ (kt + 2) rfl]
  have h3 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 3, by omega⟩ = s :=
    fun s tr => by rw [snoc_lt (n := kt + 4) _ _ (kt + 3) (by omega),
      snoc_eq (n := kt + 3) _ _ (kt + 3) rfl]
  have h4 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 4, by omega⟩ = tr :=
    fun s tr => by rw [snoc_eq (n := kt + 4) _ _ (kt + 4) rfl]
  simp only [h0, h1, h2, h3, h4]
  constructor
  · intro hc
    refine ⟨addA A x y, triA A (addA A x y), ⟨rfl, ?_⟩, ?_⟩
    · rw [hcomp]; exact (hφt _ _).mp rfl
    · exact hc.symm
  · rintro ⟨s, tr, ⟨hs_eq, ht_eq⟩, hz_eq⟩
    rw [hcomp] at ht_eq
    have hs' : addA A x y = s := hs_eq
    have htr' : triA A s = tr := (hφt s tr).mpr ht_eq
    have hz' : z = addA A tr x := hz_eq
    rw [hz', ← htr', ← hs']; rfl

theorem pa_even_mul_succ (n : A) : ∃ t : A, mulA A n (succA A n) = mulA A (ofNatA A 2) t := by
  refine pa_induction hPA (P := fun n => ∃ t : A, mulA A n (succA A n) = mulA A (ofNatA A 2) t)
    ?_ ?_ ?_ n
  · exact Definable1.ex
      ⟨0, Fin.elim0, eqFA (tMul (bvarA 0) (tSucc (bvarA 0))) (tMul (numTerm 2) (bvarA 1)),
        fun n t => by simp [eqFA, BoundedFormula.realize_bdEqual, bvarA, Term.realize_var,
          realize_tMul, realize_tSucc, realize_numTerm, snoc_apply']⟩
  · exact ⟨zeroA A, by rw [pa_zero_mul hPA, pa_mul_zero hPA]⟩
  · rintro m ⟨t, ht⟩
    refine ⟨addA A t (succA A m), ?_⟩
    have h2 : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    have h2m : mulA A (ofNatA A 2) (succA A m) = addA A (succA A m) (succA A m) := by
      rw [h2, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
    calc mulA A (succA A m) (succA A (succA A m))
        = addA A (mulA A (succA A m) (succA A m)) (succA A m) := pa_mul_succ hPA _ _
      _ = addA A (addA A (mulA A m (succA A m)) (succA A m)) (succA A m) := by
            rw [pa_succ_mul hPA]
      _ = addA A (mulA A m (succA A m)) (addA A (succA A m) (succA A m)) := by
            rw [pa_add_assoc hPA]
      _ = addA A (mulA A (ofNatA A 2) t) (mulA A (ofNatA A 2) (succA A m)) := by
            rw [ht, h2m]
      _ = mulA A (ofNatA A 2) (addA A t (succA A m)) := (pa_mul_add hPA _ _ _).symm

theorem pa_mul_two_tri (n : A) : mulA A (ofNatA A 2) (triA A n) = mulA A n (succA A n) := by
  rcases pa_even_mul_succ hPA n with ⟨t, ht⟩
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have hdiv : divA A (mulA A n (succA A n)) (ofNatA A 2) = t := by
    rw [ht]; exact pa_div_mul_cancel_left hPA h2ne
  rw [triA, hdiv, ht]

theorem pa_tri_zero : triA A (zeroA A) = zeroA A := by
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have h := pa_mul_two_tri hPA (zeroA A)
  rw [pa_zero_mul hPA] at h
  rcases (pa_mul_eq_zero_iff hPA).mp h with h2z | htz
  · exact False.elim (h2ne h2z)
  · exact htz

theorem pa_tri_succ (n : A) : triA A (succA A n) = addA A (triA A n) (succA A n) := by
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have h1 := pa_mul_two_tri hPA (succA A n)
  have h2 : mulA A (ofNatA A 2) (addA A (triA A n) (succA A n)) =
      mulA A (succA A n) (succA A (succA A n)) := by
    have h2def : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    rw [pa_mul_add hPA, pa_mul_two_tri hPA n]
    calc addA A (mulA A n (succA A n)) (mulA A (ofNatA A 2) (succA A n))
        = addA A (mulA A n (succA A n)) (addA A (succA A n) (succA A n)) := by
            rw [h2def, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
      _ = addA A (addA A (mulA A n (succA A n)) (succA A n)) (succA A n) := by
            rw [pa_add_assoc hPA]
      _ = addA A (mulA A (succA A n) (succA A n)) (succA A n) := by
            rw [← pa_succ_mul hPA]
      _ = mulA A (succA A n) (succA A (succA A n)) := (pa_mul_succ hPA _ _).symm
  have hmul := h1.trans h2.symm
  -- Cancel `ofNatA A 2` via `divA _ 2`:
  have hdiv := congrArg (fun x => divA A x (ofNatA A 2)) hmul
  simpa only [pa_div_mul_cancel_left hPA h2ne] using hdiv

theorem pa_lt_tri_succ (n : A) : ltA A n (triA A (succA A n)) := by
  refine ⟨triA A n, ?_⟩
  rw [pa_tri_succ hPA, pa_add_comm hPA (triA A n) (succA A n), pa_add_succ hPA, ← pa_succ_add hPA]

theorem pa_tri_mono {m n : A} (h : leA A m n) : leA A (triA A m) (triA A n) := by
  rcases h with ⟨d, rfl⟩
  have hP : ∀ k : A, leA A (triA A m) (triA A (addA A m k)) := by
    refine pa_induction hPA ?_ ?_ ?_
    · exact Definable1.comp2 Definable2.le (DefinableFun1.const (triA A m))
        (DefinableFun1.comp (pa_definableFun1_tri hPA) (DefinableFun1.add_left m))
    · rw [pa_add_zero hPA]; exact pa_le_refl hPA _
    · intro k ih
      rw [pa_add_succ hPA, pa_tri_succ hPA]
      exact pa_le_trans hPA ih ⟨succA A (addA A m k), rfl⟩
  exact hP d

theorem pa_cUnpair_cPair (x y : A) : cUnpairA A (cPairA A x y) = (x, y) := by
  classical
  let z := cPairA A x y
  let s₀ := addA A x y
  have hz_lt : ltA A z (triA A (succA A s₀)) := by
    rw [pa_tri_succ hPA]
    have hlt_xy : ltA A x (succA A s₀) := ⟨y, by rw [pa_add_succ hPA]⟩
    rcases hlt_xy with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    dsimp only [z, cPairA]
    rw [pa_add_assoc hPA, hw]
  have hP : Definable1 A (fun t => ltA A z (triA A (succA A t))) :=
    Definable1.comp2 Definable2.lt (DefinableFun1.const z)
      (DefinableFun1.comp (pa_definableFun1_tri hPA) DefinableFun1.succ)
  have hex : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u)) :=
    pa_least_number hPA hP ⟨s₀, hz_lt⟩
  let s : A := Classical.choose hex
  have hs_spec := Classical.choose_spec hex
  have hs_eq_s0 : s = s₀ := by
    rcases pa_lt_trichotomy hPA s s₀ with hlt | h_eq | hgt
    · -- `s < s₀` ⇒ `s + 1 ≤ s₀` ⇒ `triA (s+1) ≤ triA s₀ ≤ z`, contradicting `z < triA (s+1)`
      rcases hlt with ⟨d, hd⟩
      have hle1 : leA A (succA A s) s₀ := ⟨d, by rw [← hd, pa_add_succ hPA, ← pa_succ_add hPA]⟩
      have hle2 : leA A (triA A (succA A s)) (triA A s₀) := pa_tri_mono hPA hle1
      have hle3 : leA A (triA A s₀) z := ⟨x, rfl⟩
      have hself : ltA A z z := pa_lt_of_lt_of_le hPA hs_spec.1 (pa_le_trans hPA hle2 hle3)
      exact False.elim (pa_lt_irrefl hPA z hself)
    · exact h_eq
    · exact False.elim (hs_spec.2 s₀ hgt hz_lt)
  have hs_def : (if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
      then Classical.choose h else zeroA A) = s := dite_eq_left hex
  change (subA A z (triA A (if h : _ then Classical.choose h else zeroA A)),
        subA A (if h : _ then Classical.choose h else zeroA A)
          (subA A z (triA A (if h : _ then Classical.choose h else zeroA A)))) = (x, y)
  rw [hs_def, hs_eq_s0]
  have hx' : subA A z (triA A s₀) = x := pa_sub_add_cancel hPA (triA A s₀) x
  have hy' : subA A s₀ x = y := pa_sub_add_cancel hPA x y
  rw [hx', hy']

theorem pa_cPair_cUnpair (z : A) : cPairA A (cFstA A z) (cSndA A z) = z := by
  classical
  have hP : Definable1 A (fun t => ltA A z (triA A (succA A t))) :=
    Definable1.comp2 Definable2.lt (DefinableFun1.const z)
      (DefinableFun1.comp (pa_definableFun1_tri hPA) DefinableFun1.succ)
  have hex : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u)) :=
    pa_least_number hPA hP ⟨z, pa_lt_tri_succ hPA z⟩
  let s : A := Classical.choose hex
  have hs_spec := Classical.choose_spec hex
  have hs_def : (if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
      then Classical.choose h else zeroA A) = s := dite_eq_left hex
  have htri_le : leA A (triA A s) z := by
    rcases pa_cases hPA s with hs0 | ⟨s', hs'⟩
    · rw [hs0, pa_tri_zero hPA]; exact pa_zero_le hPA z
    · have hlt' : ltA A s' s := ⟨zeroA A, by rw [hs', pa_add_succ hPA, pa_add_zero hPA]⟩
      have hnot : ¬ ltA A z (triA A s) := by simpa only [← hs'] using hs_spec.2 s' hlt'
      rcases pa_le_total hPA (triA A s) z with hle | hlt
      · exact hle
      · by_cases heq : z = triA A s
        · exact heq ▸ pa_le_refl hPA _
        · exact False.elim (hnot ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, heq⟩))
  have hx_lt : ltA A (subA A z (triA A s)) (succA A s) := by
    have hlt1 : ltA A z (triA A (succA A s)) := hs_spec.1
    rw [pa_tri_succ hPA] at hlt1
    conv at hlt1 => lhs; rw [← pa_add_sub_of_le htri_le]
    rcases hlt1 with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [pa_add_assoc hPA] at hw
    exact pa_add_left_cancel hPA hw
  have hx_le : leA A (subA A z (triA A s)) s := (pa_lt_succ_iff_le hPA).mp hx_lt
  have hxy : addA A (subA A z (triA A s)) (subA A s (subA A z (triA A s))) = s :=
    pa_add_sub_of_le hx_le
  change cPairA A (subA A z (triA A _)) (subA A _ (subA A z (triA A _))) = z
  rw [hs_def]
  simp only [cPairA, hxy]
  exact pa_add_sub_of_le htri_le

theorem pa_cPair_inj {x₁ y₁ x₂ y₂ : A} (h : cPairA A x₁ y₁ = cPairA A x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg (cUnpairA A) h
  rw [pa_cUnpair_cPair hPA, pa_cUnpair_cPair hPA] at h1
  exact Prod.ext_iff.mp h1

theorem pa_definableFun1_cFst : DefinableFun1 A (cFstA A) := by
  rcases pa_definableFun2_cPair hPA with ⟨kp, psp, φp, hφp⟩
  -- `cFst z = x ↔ ∃ y, cPair x y = z`
  -- Vars: psp (0..kp-1), z (kp), x (kp+1), y (kp+2)
  let idxP : Fin (kp + 3) → Fin (kp + 3) := fun i =>
    if h : i.val < kp then ⟨i.val, by omega⟩
    else if h1 : i.val = kp then ⟨kp + 1, by omega⟩
    else if h2 : i.val = kp + 1 then ⟨kp + 2, by omega⟩
    else ⟨kp, by omega⟩
  refine ⟨kp, psp, BoundedFormula.ex (reindex idxP φp), fun z x => ?_⟩
  simp only [BoundedFormula.realize_ex, realize_reindex]
  have hcomp : ∀ y : A, Fin.snoc (Fin.snoc (Fin.snoc psp z) x) y ∘ idxP =
      Fin.snoc (Fin.snoc (Fin.snoc psp x) y) z := fun y => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxP]
    by_cases h1' : i < kp
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = kp
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kp + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hx
    refine ⟨cSndA A z, ?_⟩
    rw [hcomp]; exact (hφp x (cSndA A z) z).mp (by rw [← hx, pa_cPair_cUnpair hPA])
  · rintro ⟨y, hy⟩
    rw [hcomp] at hy
    have hp := (hφp x y z).mpr hy
    have hu := congrArg (cUnpairA A) hp
    rw [pa_cUnpair_cPair hPA] at hu
    exact (Prod.ext_iff.mp hu).1.symm

theorem pa_definableFun1_cSnd : DefinableFun1 A (cSndA A) := by
  rcases pa_definableFun2_cPair hPA with ⟨kp, psp, φp, hφp⟩
  -- `cSnd z = y ↔ ∃ x, cPair x y = z`
  -- Vars: psp (0..kp-1), z (kp), y (kp+1), x (kp+2)
  let idxP : Fin (kp + 3) → Fin (kp + 3) := fun i =>
    if h : i.val < kp then ⟨i.val, by omega⟩
    else if h1 : i.val = kp then ⟨kp + 2, by omega⟩
    else if h2 : i.val = kp + 1 then ⟨kp + 1, by omega⟩
    else ⟨kp, by omega⟩
  refine ⟨kp, psp, BoundedFormula.ex (reindex idxP φp), fun z y => ?_⟩
  simp only [BoundedFormula.realize_ex, realize_reindex]
  have hcomp : ∀ x : A, Fin.snoc (Fin.snoc (Fin.snoc psp z) y) x ∘ idxP =
      Fin.snoc (Fin.snoc (Fin.snoc psp x) y) z := fun x => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxP]
    by_cases h1' : i < kp
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = kp
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kp + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hy
    refine ⟨cFstA A z, ?_⟩
    rw [hcomp]; exact (hφp (cFstA A z) y z).mp (by rw [← hy, pa_cPair_cUnpair hPA])
  · rintro ⟨x, hx⟩
    rw [hcomp] at hx
    have hp := (hφp x y z).mpr hx
    have hu := congrArg (cUnpairA A) hp
    rw [pa_cUnpair_cPair hPA] at hu
    exact (Prod.ext_iff.mp hu).2.symm

theorem pa_cFst_le (z : A) : leA A (cFstA A z) z := by
  have hz : z = addA A (triA A (addA A (cFstA A z) (cSndA A z))) (cFstA A z) :=
    (pa_cPair_cUnpair hPA z).symm
  exact ⟨triA A (addA A (cFstA A z) (cSndA A z)), by rw [pa_add_comm hPA]; exact hz.symm⟩

theorem pa_cSnd_le (z : A) : leA A (cSndA A z) z := by
  by_cases hz0 : z = zeroA A
  · subst hz0
    have h0 : cPairA A (zeroA A) (zeroA A) = zeroA A := by
      simp [cPairA, pa_add_zero hPA, pa_tri_zero hPA]
    have hs0 := (congrArg (fun t => (cUnpairA A t).2) h0).symm
    rw [pa_cUnpair_cPair hPA] at hs0
    change cSndA A (zeroA A) = zeroA A at hs0
    rw [hs0]; exact pa_zero_le hPA _
  · have htri : leA A (cSndA A z) (cPairA A (cFstA A z) (cSndA A z)) := by
      have h1 : leA A (cSndA A z) (addA A (cFstA A z) (cSndA A z)) :=
        ⟨cFstA A z, pa_add_comm hPA _ _⟩
      rcases pa_cases hPA (addA A (cFstA A z) (cSndA A z)) with hxy0 | ⟨u, hu⟩
      · have he := (pa_add_eq_zero_iff hPA).mp hxy0
        have hc : cPairA A (cFstA A z) (cSndA A z) = zeroA A := by
          rw [cPairA, hxy0, pa_tri_zero hPA, he.1, pa_add_zero hPA]
        rw [pa_cPair_cUnpair hPA] at hc
        exact False.elim (hz0 hc)
      · have hle_tri : leA A (addA A (cFstA A z) (cSndA A z))
            (triA A (addA A (cFstA A z) (cSndA A z))) := by
          rw [hu]
          rcases pa_lt_tri_succ hPA u with ⟨w, hw⟩
          exact ⟨w, by rw [pa_succ_add hPA, ← pa_add_succ hPA, hw]⟩
        exact pa_le_trans hPA (pa_le_trans hPA h1 hle_tri) ⟨cFstA A z, rfl⟩
    simpa only [pa_cPair_cUnpair hPA] using htri

end CantorPA

section PairQuantifiers

variable {A : Type} [L_arith.Structure A]

theorem Definable2.of_pair (hPA : A ⊨ PA) {R : A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cSndA A w))) :
    Definable2 A R := by
  refine Definable2.equiv (fun x y => ?_) (Definable2.comp_fun2 h (pa_definableFun2_cPair hPA))
  have hup := pa_cUnpair_cPair hPA x y
  have hf : cFstA A (cPairA A x y) = x := (Prod.ext_iff.mp hup).1
  have hs : cSndA A (cPairA A x y) = y := (Prod.ext_iff.mp hup).2
  rw [hf, hs]

theorem pa_definable1_ex (hPA : A ⊨ PA) {R : A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cSndA A w))) :
    Definable1 A (fun x => ∃ y : A, R x y) :=
  Definable1.ex (Definable2.of_pair hPA h)

theorem Definable1.ex_pair (hPA : A ⊨ PA) {R : A → A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cFstA A (cSndA A w)) (cSndA A (cSndA A w)))) :
    Definable1 A (fun x => ∃ y z : A, R x y z) := by
  have h2 : Definable2 A (fun x w => R x (cFstA A w) (cSndA A w)) :=
    Definable2.of_pair hPA h
  refine Definable1.equiv (fun x => ?_) (Definable1.ex h2)
  constructor
  · rintro ⟨y, z, hyz⟩
    refine ⟨cPairA A y z, ?_⟩
    have hup := pa_cUnpair_cPair hPA y z
    change R x (cUnpairA A (cPairA A y z)).1 (cUnpairA A (cPairA A y z)).2
    rw [hup]; exact hyz
  · rintro ⟨w, hw⟩
    exact ⟨cFstA A w, cSndA A w, hw⟩

theorem Definable1.all_pair (hPA : A ⊨ PA) {R : A → A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cFstA A (cSndA A w)) (cSndA A (cSndA A w)))) :
    Definable1 A (fun x => ∀ y z : A, R x y z) := by
  refine Definable1.equiv (fun x => ?_) (Definable1.ex_pair hPA
    (R := fun x y z => ¬ R x y z) h.not).not
  push Not; rfl

end PairQuantifiers

/-! ### Gödel’s β Function -/

/-- Gödel's `β`-function: `betaA A a b i := modA A a (succA A (mulA A (succA A i) b))`. -/
noncomputable def betaA (A : Type) [L_arith.Structure A] (a b i : A) : A :=
  modA A a (succA A (mulA A (succA A i) b))

section BetaPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_beta {fa fb fi : A → A}
    (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb) (hfi : DefinableFun1 A fi) :
    DefinableFun1 A (fun x => betaA A (fa x) (fb x) (fi x)) := by
  have heq : (fun x => betaA A (fa x) (fb x) (fi x)) =
      (fun x => modA A (fa x) (succA A (mulA A (succA A (fi x)) (fb x)))) := rfl
  rw [heq]
  exact DefinableFun1.app2 (pa_definableFun2_mod hPA) hfa
    (DefinableFun1.comp DefinableFun1.succ
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.comp DefinableFun1.succ hfi) hfb))

/-- Gödel’s β function is definable in its index for fixed code parameters. -/
theorem pa_definableFun1_beta_left (a b : A) :
    DefinableFun1 A (fun i => betaA A a b i) :=
  pa_definableFun1_beta hPA (.const a) (.const b) .id

/-- Bezout's identity for coprime nonzero elements in `A ⊨ PA` (without subtraction). -/
theorem pa_bezout {u v : A} (hu : u ≠ zeroA A) (hv : v ≠ zeroA A) (hcop : coprimeA A u v) :
    ∃ s t : A, mulA A s u = addA A (mulA A t v) (ofNatA A 1) := by
  -- Predicate `d > 0 ∧ ∃ s t, s*u + d = t*v ∨ t*v + d = s*u`
  let P : A → Prop := fun d => ltA A (zeroA A) d ∧
    ∃ s t : A, addA A (mulA A s u) d = mulA A t v ∨ addA A (mulA A t v) d = mulA A s u
  have hP : Definable1 A P := by
    -- Vars: ps = ![u, v] (0 = u, 1 = v), 2 = d, 3 = s, 4 = t
    let φst : L_arith.BoundedFormula Empty 5 :=
      eqFA (tAdd (tMul (bvarA 3) (bvarA 0)) (bvarA 2)) (tMul (bvarA 4) (bvarA 1)) ⊔
      eqFA (tAdd (tMul (bvarA 4) (bvarA 1)) (bvarA 2)) (tMul (bvarA 3) (bvarA 0))
    let φd : L_arith.BoundedFormula Empty 3 :=
      BoundedFormula.ex (eqFA (tAdd tZero (tSucc (bvarA 3))) (bvarA 2)) ⊓
      BoundedFormula.ex (BoundedFormula.ex φst)
    refine ⟨2, ![u, v], φd, fun d => ?_⟩
    simp only [φd, φst, eqFA, bvarA, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_var,
      realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr, snoc_apply']
    rfl
  have hu_pos : ltA A (zeroA A) u := by
    rcases pa_cases hPA u with rfl | ⟨u', rfl⟩
    · exact False.elim (hu rfl)
    · exact ⟨u', pa_zero_add hPA _⟩
  have hPu : P u :=
    ⟨hu_pos, ofNatA A 1, zeroA A, Or.inr (by
      rw [pa_zero_mul hPA, pa_zero_add hPA, pa_ofNat_succ, pa_ofNat_zero,
        pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA])⟩
  have hv_pos : ltA A (zeroA A) v := by
    rcases pa_cases hPA v with rfl | ⟨v', rfl⟩
    · exact False.elim (hv rfl)
    · exact ⟨v', pa_zero_add hPA _⟩
  have hPv : P v :=
    ⟨hv_pos, zeroA A, ofNatA A 1, Or.inl (by
      rw [pa_zero_mul hPA, pa_zero_add hPA, pa_ofNat_succ, pa_ofNat_zero,
        pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA])⟩
  rcases pa_least_number hPA hP ⟨u, hPu⟩ with ⟨d, ⟨hd_pos, s, t, hst⟩, hmin⟩
  have hd0 : d ≠ zeroA A := fun hd0 => pa_not_lt_zero hPA (zeroA A) (hd0 ▸ hd_pos)
  have hd_dvd_left : ∀ {a b s' t' : A},
      (∀ r : A, ltA A r d → ¬ (ltA A (zeroA A) r ∧ ∃ x y : A,
        addA A (mulA A x a) r = mulA A y b ∨ addA A (mulA A y b) r = mulA A x a)) →
      leA A d a →
      (addA A (mulA A s' a) d = mulA A t' b ∨ addA A (mulA A t' b) d = mulA A s' a) →
      dvdA A d a := by
    intro a b s' t' hmin_ab hd_le_a hab
    let q := divA A a d
    let r := modA A a d
    have ha_eq : a = addA A (mulA A d q) r := pa_div_add_mod hPA a d hd0
    have hr_lt : ltA A r d := pa_mod_lt hPA a d hd0
    by_cases hr0 : r = zeroA A
    · refine ⟨q, ?_⟩; rw [ha_eq, hr0, pa_add_zero hPA]
    · have hr_pos : ltA A (zeroA A) r := by
        rcases pa_cases hPA r with hr0' | ⟨r', hr'⟩
        · exact False.elim (hr0 hr0')
        · exact ⟨r', by rw [pa_zero_add hPA, hr']⟩
      have hq0 : q ≠ zeroA A := by
        intro hqz
        rw [hqz, pa_mul_zero hPA, pa_zero_add hPA] at ha_eq
        rw [← ha_eq] at hr_lt
        exact pa_lt_irrefl hPA a (pa_lt_of_lt_of_le hPA hr_lt hd_le_a)
      rcases pa_cases hPA q with hqz | ⟨q', hqs⟩
      · exact False.elim (hq0 hqz)
      · refine False.elim (hmin_ab r hr_lt ⟨hr_pos, ?_⟩)
        rcases hab with heq | heq
        · -- `s'*a + d = t'*b` ⇒ `(q*t')*b + r = (q*s'+1)*a`
          refine ⟨succA A (mulA A q s'), mulA A q t', Or.inr ?_⟩
          calc addA A (mulA A (mulA A q t') b) r
              = addA A (mulA A q (mulA A t' b)) r := by rw [pa_mul_assoc hPA]
            _ = addA A (mulA A q (addA A (mulA A s' a) d)) r := by rw [← heq]
            _ = addA A (addA A (mulA A q (mulA A s' a)) (mulA A q d)) r := by rw [pa_mul_add hPA]
            _ = addA A (mulA A (mulA A q s') a) (addA A (mulA A d q) r) := by
                  rw [pa_add_assoc hPA, pa_mul_assoc hPA, pa_mul_comm hPA q d]
            _ = addA A (mulA A (mulA A q s') a) a := by rw [← ha_eq]
            _ = mulA A (succA A (mulA A q s')) a := (pa_succ_mul hPA _ _).symm
        · -- `t'*b + d = s'*a` ⇒ `s' ≠ 0`, write `q*s' = w + 1` ⇒ `w*a + r = (q*t')*b`
          have hs0 : s' ≠ zeroA A := by
            intro hsz
            rw [hsz, pa_zero_mul hPA] at heq
            have hde := (pa_add_eq_zero_iff hPA).mp heq
            exact hd0 hde.2
          rcases pa_cases hPA s' with hsz | ⟨s₀, hs₀⟩
          · exact False.elim (hs0 hsz)
          · have hqs_ne : mulA A q s' ≠ zeroA A := by
              intro h0
              rcases (pa_mul_eq_zero_iff hPA).mp h0 with hqz | hsz
              · exact hq0 hqz
              · exact hs0 hsz
            rcases pa_cases hPA (mulA A q s') with h0 | ⟨w, hw⟩
            · exact False.elim (hqs_ne h0)
            · refine ⟨w, mulA A q t', Or.inl ?_⟩
              have hmul_eq : mulA A q (addA A (mulA A t' b) d) = mulA A q (mulA A s' a) :=
                congrArg (mulA A q) heq
              rw [pa_mul_add hPA, ← pa_mul_assoc hPA, ← pa_mul_assoc hPA, hw,
                pa_succ_mul hPA] at hmul_eq
              -- `((q*t')*b) + q*d = w*a + a = w*a + (d*q + r)`
              have hmul_eq2 : addA A (mulA A (mulA A q t') b) (mulA A d q) =
                  addA A (addA A (mulA A w a) r) (mulA A d q) := by
                calc addA A (mulA A (mulA A q t') b) (mulA A d q)
                    = addA A (mulA A (mulA A q t') b) (mulA A q d) := by rw [pa_mul_comm hPA d q]
                  _ = addA A (mulA A w a) a := hmul_eq
                  _ = addA A (mulA A w a) (addA A (mulA A d q) r) := by rw [← ha_eq]
                  _ = addA A (addA A (mulA A w a) r) (mulA A d q) := by
                        rw [pa_add_assoc hPA, pa_add_comm hPA (mulA A d q) r, ← pa_add_assoc hPA]
              exact (pa_add_right_cancel hPA hmul_eq2).symm
  have hd_le_u : leA A d u := by
    rcases pa_le_total hPA d u with hle | hlt
    · exact hle
    · by_cases hdu : u = d
      · exact hdu ▸ pa_le_refl hPA _
      · exact False.elim (hmin u ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, hdu⟩) hPu)
  have hd_le_v : leA A d v := by
    rcases pa_le_total hPA d v with hle | hlt
    · exact hle
    · by_cases hdv : v = d
      · exact hdv ▸ pa_le_refl hPA _
      · exact False.elim (hmin v ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, hdv⟩) hPv)
  have hdu : dvdA A d u := hd_dvd_left hmin hd_le_u hst
  have hdv : dvdA A d v := by
    refine hd_dvd_left (s' := t) (t' := s)
      (fun r hr ⟨hrp, x, y, hxy⟩ => hmin r hr ⟨hrp, y, x, hxy.symm⟩) hd_le_v ?_
    exact hst.symm
  have hd1 : d = ofNatA A 1 := hcop d hdu hdv
  rw [hd1] at hst
  rcases hst with heq | heq
  · -- `s*u + 1 = t*v` ⇒ produce `s₁*u = t₁*v + 1`
    rcases pa_cases hPA v with rfl | ⟨v', rfl⟩
    · exact False.elim (hv rfl)
    · rcases pa_cases hPA v' with h0 | ⟨v'', rfl⟩
      · -- `v = 1`
        rw [h0]
        rcases pa_cases hPA u with rfl | ⟨u', rfl⟩
        · exact False.elim (hu rfl)
        · refine ⟨ofNatA A 1, u', ?_⟩
          rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA,
            pa_mul_succ hPA, pa_mul_zero hPA, pa_zero_add hPA, pa_add_succ hPA, pa_add_zero hPA]
      · -- `v = succ (succ v'')` (`v' = succ v''`), and `t ≠ 0` since `t*v = s*u + 1`
        have ht0 : t ≠ zeroA A := by
          intro htz
          rw [htz, pa_zero_mul hPA] at heq
          exact pa_succ_ne_zero hPA (mulA A s u)
            (by
              rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA] at heq; exact heq)
        rcases pa_cases hPA t with htz | ⟨t', rfl⟩
        · exact False.elim (ht0 htz)
        · let v' := succA A v''
          have hv1 : mulA A v' (ofNatA A 1) = v' := by
            rw [pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA, pa_mul_zero hPA, pa_zero_add hPA]
          refine ⟨mulA A v' s, addA A (mulA A v' t') v'', ?_⟩
          have h1 : addA A (mulA A (mulA A v' s) u) (succA A v') =
              addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (ofNatA A 1))
                (succA A v') := by
            calc addA A (mulA A (mulA A v' s) u) (succA A v')
                = addA A (mulA A v' (mulA A s u)) (addA A v' (ofNatA A 1)) := by
                    rw [pa_mul_assoc hPA]
                    congr 1
                    rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]
              _ = addA A (addA A (mulA A v' (mulA A s u)) v') (ofNatA A 1) := by
                    rw [pa_add_assoc hPA]
              _ = addA A (mulA A v' (addA A (mulA A s u) (ofNatA A 1))) (ofNatA A 1) := by
                    rw [pa_mul_add hPA, hv1]
              _ = addA A (mulA A v' (mulA A (succA A t') (succA A v'))) (ofNatA A 1) := by
                    rw [heq]
              _ = addA A (mulA A (mulA A v' (succA A t')) (succA A v')) (ofNatA A 1) := by
                    rw [← pa_mul_assoc hPA]
              _ = addA A (mulA A (succA A (addA A (mulA A v' t') v'')) (succA A v')) (ofNatA A 1) :=
                by
                    have hmv : mulA A v' (succA A t') = succA A (addA A (mulA A v' t') v'') := by
                      rw [pa_mul_succ hPA, show v' = succA A v'' from rfl, pa_add_succ hPA]
                    rw [hmv]
              _ = addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (succA A v'))
                (ofNatA A 1) := by
                    rw [pa_succ_mul hPA]
              _ = addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (ofNatA A 1))
                (succA A v') := by
                    rw [pa_add_assoc hPA, pa_add_comm hPA (succA A v') (ofNatA A 1),
                      ← pa_add_assoc hPA]
          exact pa_add_right_cancel hPA h1
  · exact ⟨s, t, heq.symm⟩

private theorem pa_dvd_lcm_le (n M : A) :
    ∃ B : A, ltA A M B ∧ ∀ d : A, ltA A (zeroA A) d → leA A d n → dvdA A d B := by
  have hP : Definable1 A (fun k => ∃ B : A, ltA A M B ∧
      ∀ d : A, ltA A (zeroA A) d → leA A d k → dvdA A d B) := by
    -- Vars: ps = ![M] (0 = M), 1 = k, 2 = B, 3 = d
    let φltM : L_arith.BoundedFormula Empty 3 :=
      BoundedFormula.ex (eqFA (tAdd (bvarA 0) (tSucc (bvarA 3))) (bvarA 2))
    let φposD : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tAdd tZero (tSucc (bvarA 4))) (bvarA 3))
    let φleDK : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tAdd (bvarA 3) (bvarA 4)) (bvarA 1))
    let φdvdDB : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tMul (bvarA 3) (bvarA 4)) (bvarA 2))
    let φB : L_arith.BoundedFormula Empty 2 :=
      BoundedFormula.ex (φltM ⊓ BoundedFormula.all (φposD ⟹ φleDK ⟹ φdvdDB))
    refine ⟨1, ![M], φB, fun k => ?_⟩
    simp only [φB, φltM, φposD, φleDK, φdvdDB, eqFA, bvarA,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul,
      Sum.elim_inr, snoc_apply']
    rfl
  refine pa_induction hPA hP ?_ ?_ n
  · refine ⟨succA A M, ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩, fun d hdpos hdle => ?_⟩
    have hd0 : d = zeroA A :=
      pa_le_antisymm hPA hdle (pa_zero_le hPA d)
    exact False.elim (pa_not_lt_zero hPA (zeroA A) (hd0 ▸ hdpos))
  · rintro k ⟨B₀, hMB0, hdvd0⟩
    refine ⟨mulA A B₀ (succA A k), ?_, fun d hdpos hdle => ?_⟩
    · have hle : leA A B₀ (mulA A B₀ (succA A k)) := by
        rw [pa_mul_comm hPA]; exact pa_le_mul_of_ne_zero hPA (pa_succ_ne_zero hPA k)
      exact pa_lt_of_lt_of_le hPA hMB0 hle
    · rcases (pa_le_succ_iff_le_or_eq hPA).mp hdle with hdk | rfl
      · exact pa_dvd_mul_left hPA d B₀ (succA A k) (hdvd0 d hdpos hdk)
      · exact ⟨B₀, pa_mul_comm hPA (succA A k) B₀⟩

private theorem pa_coprime_mul_left {u v w : A}
    (hu : u ≠ zeroA A) (hw : w ≠ zeroA A)
    (h1 : coprimeA A u w) (h2 : coprimeA A v w) :
    coprimeA A (mulA A u v) w := by
  intro d hduv hdw
  rcases pa_bezout hPA hu hw h1 with ⟨s, t, hst⟩
  -- `s * (u * v) = (t * v) * w + v`
  have hmul : addA A (mulA A (mulA A t v) w) v = mulA A s (mulA A u v) := by
    calc addA A (mulA A (mulA A t v) w) v
        = addA A (mulA A (mulA A t w) v) (mulA A (ofNatA A 1) v) := by
            rw [pa_mul_assoc hPA t v w, pa_mul_comm hPA v w, ← pa_mul_assoc hPA t w v,
              pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
      _ = mulA A (addA A (mulA A t w) (ofNatA A 1)) v := (pa_add_mul hPA _ _ _).symm
      _ = mulA A (mulA A s u) v := by rw [← hst]
      _ = mulA A s (mulA A u v) := pa_mul_assoc hPA s u v
  have hd_left : dvdA A d (mulA A (mulA A t v) w) := pa_dvd_mul_right hPA d _ w hdw
  have hd_right : dvdA A d (mulA A s (mulA A u v)) := pa_dvd_mul_right hPA d s _ hduv
  have hdv : dvdA A d v := pa_dvd_add_cancel hPA hd_left (hmul.symm ▸ hd_right)
  exact h2 d hdv hdw

private theorem pa_crt_step {M m a_old y : A}
    (hM : M ≠ zeroA A) (hm : m ≠ zeroA A) (hym : ltA A y m) (hcop : coprimeA A M m) :
    ∃ a_new : A, modA A a_new M = modA A a_old M ∧ modA A a_new m = y := by
  rcases pa_bezout hPA hM hm hcop with ⟨u₁, v₁, huv1⟩
  have hcop' : coprimeA A m M := fun d hdm hdM => hcop d hdM hdm
  rcases pa_bezout hPA hm hM hcop' with ⟨u₂, v₂, huv2⟩
  let a_new := addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M))
  refine ⟨a_new, ?_, ?_⟩
  · -- mod M
    have heqM : a_new = addA A a_old (mulA A (addA A (mulA A a_old v₂) (mulA A y u₁)) M) := by
      calc a_new
          = addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M)) := rfl
        _ = addA A (mulA A a_old (addA A (mulA A v₂ M) (ofNatA A 1))) (mulA A y (mulA A u₁ M)) := by
              rw [huv2]
        _ = addA A (addA A (mulA A a_old (mulA A v₂ M)) a_old) (mulA A (mulA A y u₁) M) := by
              rw [pa_mul_add hPA, pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA, pa_mul_zero hPA,
                pa_zero_add hPA, pa_mul_assoc hPA y u₁ M]
        _ = addA A a_old (addA A (mulA A (mulA A a_old v₂) M) (mulA A (mulA A y u₁) M)) := by
              rw [pa_add_comm hPA (mulA A a_old (mulA A v₂ M)) a_old, pa_add_assoc hPA,
                pa_mul_assoc hPA a_old v₂ M]
        _ = addA A a_old (mulA A (addA A (mulA A a_old v₂) (mulA A y u₁)) M) := by
              rw [← pa_add_mul hPA]
    rw [heqM, pa_mod_add_mul_right hPA]
  · -- mod m
    have heqm : a_new = addA A y (mulA A (addA A (mulA A a_old u₂) (mulA A y v₁)) m) := by
      calc a_new
          = addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M)) := rfl
        _ = addA A (mulA A (mulA A a_old u₂) m) (mulA A y (addA A (mulA A v₁ m) (ofNatA A 1))) := by
              rw [pa_mul_assoc hPA a_old u₂ m, huv1]
        _ = addA A (mulA A (mulA A a_old u₂) m) (addA A (mulA A (mulA A y v₁) m) y) := by
              rw [pa_mul_add hPA, pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA, pa_mul_zero hPA,
                pa_zero_add hPA, pa_mul_assoc hPA y v₁ m]
        _ = addA A y (addA A (mulA A (mulA A a_old u₂) m) (mulA A (mulA A y v₁) m)) := by
              rw [pa_add_comm hPA (mulA A (mulA A y v₁) m) y, ← pa_add_assoc hPA,
                pa_add_comm hPA _ y, pa_add_assoc hPA]
        _ = addA A y (mulA A (addA A (mulA A a_old u₂) (mulA A y v₁)) m) := by
              rw [← pa_add_mul hPA]
    rw [heqm, pa_mod_add_mul_right hPA, pa_mod_eq_of_lt hPA hym]

/-- Gödel's `β`-sequence extension lemma inside any `A ⊨ PA`. -/
theorem pa_beta_extend (a b n x : A) :
    ∃ a' b' : A,
      (∀ i : A, ltA A i n → betaA A a' b' i = betaA A a b i) ∧
      betaA A a' b' n = x := by
  classical
  rcases pa_dvd_lcm_le hPA n (addA A a x) with ⟨b', hlt_b', hdvd_b'⟩
  let m : A → A := fun i => succA A (mulA A (succA A i) b')
  let target : A → A := fun i => if ltA A i n then betaA A a b i else x
  have hm_ne : ∀ i : A, m i ≠ zeroA A := fun i => pa_succ_ne_zero hPA _
  have htarget_lt : ∀ i : A, leA A i n → ltA A (target i) (m i) := by
    intro i _
    have hb_le_m : leA A b' (m i) := by
      have h1 : leA A b' (mulA A (succA A i) b') :=
        pa_le_mul_of_ne_zero hPA (pa_succ_ne_zero hPA i)
      exact pa_le_trans hPA h1 ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA,
        pa_add_zero hPA]⟩
    have hle_ax : leA A (target i) (addA A a x) := by
      dsimp only [target]
      split_ifs
      · exact pa_le_trans hPA (pa_mod_le hPA _ _) ⟨x, rfl⟩
      · exact ⟨a, pa_add_comm hPA x a⟩
    exact pa_lt_of_lt_of_le hPA (pa_lt_of_lt_of_le hPA
      (by
        rcases hle_ax with ⟨w, hw⟩
        -- `target i ≤ a + x < b'`
        rcases hlt_b' with ⟨u, hu⟩
        refine ⟨addA A w u, ?_⟩
        rw [← hu, ← hw, pa_add_assoc hPA, ← pa_add_succ hPA])
      hb_le_m) (pa_le_refl hPA _)
  have hpair_coprime : ∀ i j : A, ltA A i j → leA A j n → coprimeA A (m i) (m j) := by
    intro i j hij hjn d hdi hdj
    rcases hij with ⟨k', hk'⟩
    let k := succA A k'
    have hk_pos : ltA A (zeroA A) k := ⟨k', pa_zero_add hPA _⟩
    have hk_le_n : leA A k n :=
      pa_le_trans hPA ⟨i, by rw [pa_add_comm hPA, hk']⟩ hjn
    have hkb : dvdA A k b' := hdvd_b' k hk_pos hk_le_n
    have hmj_eq : m j = addA A (m i) (mulA A k b') := by
      dsimp only [m, k]
      calc succA A (mulA A (succA A j) b')
          = succA A (mulA A (addA A (succA A i) (succA A k')) b') := by
              rw [← hk', pa_succ_add hPA]
        _ = succA A (addA A (mulA A (succA A i) b') (mulA A (succA A k') b')) := by
              rw [pa_add_mul hPA]
        _ = addA A (succA A (mulA A (succA A i) b')) (mulA A (succA A k') b') := by
              rw [pa_succ_add hPA]
    have hdkb : dvdA A d (mulA A k b') :=
      pa_dvd_add_cancel hPA hdi (hmj_eq ▸ hdj)
    -- `1 + (i+1)*b' = d*q` ⇒ `k + k*(i+1)*b' = k*d*q`, and `d ∣ k*b'`, so `d ∣ k ∣ b'`, hence `d ∣
    -- 1`.
    have hdi' := hdi
    rcases hdi' with ⟨q, hq⟩
    have hmulk : addA A (mulA A (succA A i) (mulA A k b')) k = mulA A d (mulA A q k) := by
      have h1 := congrArg (fun z => mulA A z k) hq
      dsimp only [m] at h1
      rw [pa_mul_assoc hPA d q k, pa_succ_mul hPA,
        pa_mul_assoc hPA (succA A i) b' k, pa_mul_comm hPA b' k] at h1
      exact h1.symm
    have hdk : dvdA A d k :=
      pa_dvd_add_cancel hPA (pa_dvd_mul_right hPA d (succA A i) (mulA A k b') hdkb)
        ⟨mulA A q k, hmulk.symm⟩
    have hdb' : dvdA A d b' := pa_dvd_trans hPA hdk hkb
    have hd1 : dvdA A d (ofNatA A 1) := by
      have hm_eq : m i = addA A (mulA A (succA A i) b') (ofNatA A 1) := by
        dsimp only [m]; rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]
      exact pa_dvd_add_cancel hPA (pa_dvd_mul_right hPA d (succA A i) b' hdb') (hm_eq ▸ hdi)
    exact (pa_dvd_one_iff hPA).mp hd1
  -- CRT induction on `k ≤ succ n`
  let P_crt : A → Prop := fun k =>
    leA A k (succA A n) → ∃ M a_k : A, M ≠ zeroA A ∧
      (∀ i : A, ltA A i k → dvdA A (m i) M ∧
        (ltA A i n → betaA A a_k b' i = betaA A a b i) ∧ (i = n → betaA A a_k b' i = x)) ∧
      (∀ j : A, leA A k j → leA A j n → coprimeA A M (m j))
  have hP_crt : Definable1 A P_crt := by
    have h_m : DefinableFun1 A m :=
      DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b'))
    have h_beta_ab : DefinableFun1 A (fun i => betaA A a b i) := pa_definableFun1_beta_left hPA a b
    -- Helper: given `(k, M, a_k)` packed as `w = cPair k (cPair M a_k)`
    let fk : A → A := cFstA A
    let fM : A → A := fun w => cFstA A (cSndA A w)
    let fak : A → A := fun w => cSndA A (cSndA A w)
    have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
    have hfM : DefinableFun1 A fM :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfak : DefinableFun1 A fak :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have h_cond1 : Definable1 A (fun w =>
        ∀ i : A, ltA A i (fk w) → dvdA A (m i) (fM w) ∧
          (ltA A i n → betaA A (fak w) b' i = betaA A a b i) ∧
          (i = n → betaA A (fak w) b' i = x)) := by
      refine Definable1.all ?_
      have h_lt_k : Definable2 A (fun w i => ltA A i (fk w)) :=
        Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)
      have h_m_i : DefinableFun2 A (fun _ i => m i) := DefinableFun2.comp_right h_m
      have h_dvd : Definable2 A (fun w i => dvdA A (m i) (fM w)) :=
        Definable2.app2 pa_definable2_dvd h_m_i (DefinableFun2.comp_left hfM)
      have h_beta_ak : DefinableFun2 A (fun w i => betaA A (fak w) b' i) :=
        DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfak) h_m_i
      have h_lt_n : Definable2 A (fun _ i => ltA A i n) :=
        Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.const n)
      have h_eq_ab : Definable2 A (fun w i => betaA A (fak w) b' i = betaA A a b i) :=
        Definable2.eq_fun2 h_beta_ak (DefinableFun2.comp_right h_beta_ab)
      have h_eq_n : Definable2 A (fun _ i => i = n) :=
        Definable2.eq_fun2 DefinableFun2.snd (DefinableFun2.const n)
      have h_eq_x : Definable2 A (fun w i => betaA A (fak w) b' i = x) :=
        Definable2.eq_fun2 h_beta_ak (DefinableFun2.const x)
      exact h_lt_k.imp (h_dvd.and ((h_lt_n.imp h_eq_ab).and (h_eq_n.imp h_eq_x)))
    have h_cond2 : Definable1 A (fun w =>
        ∀ j : A, leA A (fk w) j → leA A j n → coprimeA A (fM w) (m j)) := by
      refine Definable1.all ?_
      refine Definable2.of_pair hPA ?_
      -- Single variable `u = cPair w j`: `w = cFst u`, `j = cSnd u`
      have h_le1 : Definable1 A (fun u => leA A (fk (cFstA A u)) (cSndA A u)) :=
        Definable1.comp2 Definable2.le (hfk.comp (pa_definableFun1_cFst hPA))
          (pa_definableFun1_cSnd hPA)
      have h_le2 : Definable1 A (fun u => leA A (cSndA A u) n) :=
        Definable1.comp2 Definable2.le (pa_definableFun1_cSnd hPA) (DefinableFun1.const n)
      have h_cop : Definable1 A (fun u =>
          ∀ d : A, dvdA A d (fM (cFstA A u)) → dvdA A d (m (cSndA A u)) → d = ofNatA A 1) := by
        refine Definable1.all ?_
        have h_dvd1 : Definable2 A (fun u d => dvdA A d (fM (cFstA A u))) :=
          Definable2.app2 pa_definable2_dvd DefinableFun2.snd
            (DefinableFun2.comp_left (hfM.comp (pa_definableFun1_cFst hPA)))
        have h_dvd2 : Definable2 A (fun u d => dvdA A d (m (cSndA A u))) :=
          Definable2.app2 pa_definable2_dvd DefinableFun2.snd
            (DefinableFun2.comp_left (h_m.comp (pa_definableFun1_cSnd hPA)))
        have h_d1 : Definable2 A (fun _ d => d = ofNatA A 1) :=
          Definable2.eq_fun2 DefinableFun2.snd (DefinableFun2.const (ofNatA A 1))
        exact h_dvd1.imp (h_dvd2.imp h_d1)
      exact h_le1.imp (h_le2.imp h_cop)
    have h_body : Definable1 A (fun w =>
        fM w ≠ zeroA A ∧
        (∀ i : A, ltA A i (fk w) → dvdA A (m i) (fM w) ∧
          (ltA A i n → betaA A (fak w) b' i = betaA A a b i) ∧
          (i = n → betaA A (fak w) b' i = x)) ∧
        (∀ j : A, leA A (fk w) j → leA A j n → coprimeA A (fM w) (m j))) :=
      ((Definable1.eq_const_right hfM).not).and (h_cond1.and h_cond2)
    have h_ex : Definable1 A (fun k => ∃ M a_k : A,
        M ≠ zeroA A ∧
        (∀ i : A, ltA A i k → dvdA A (m i) M ∧
          (ltA A i n → betaA A a_k b' i = betaA A a b i) ∧
          (i = n → betaA A a_k b' i = x)) ∧
        (∀ j : A, leA A k j → leA A j n → coprimeA A M (m j))) :=
      Definable1.ex_pair hPA h_body
    exact (Definable1.comp2 Definable2.le DefinableFun1.id
      (DefinableFun1.const (succA A n))).imp h_ex
  have hcrt : P_crt (succA A n) := by
    refine pa_induction hPA hP_crt ?_ ?_ (succA A n)
    · intro _
      refine ⟨ofNatA A 1, zeroA A, pa_succ_ne_zero hPA _, ?_, ?_⟩
      · intro i hi; exact False.elim (pa_not_lt_zero hPA i hi)
      · intro j _ _ d hd1 _; exact (pa_dvd_one_iff hPA).mp hd1
    · intro k ih hk_le
      have hk_le_pred : leA A k (succA A n) :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA,
          pa_add_zero hPA]⟩ hk_le
      have hk_le_n : leA A k n := by
        rcases hk_le with ⟨e, he⟩
        refine ⟨e, ?_⟩
        rw [pa_succ_add hPA] at he
        exact pa_succ_inj hPA he
      rcases ih hk_le_pred with ⟨M, a_k, hM_ne, h_old, h_cop⟩
      have hcop_k : coprimeA A M (m k) := h_cop k (pa_le_refl hPA k) hk_le_n
      rcases pa_crt_step hPA hM_ne (hm_ne k) (htarget_lt k hk_le_n) hcop_k with ⟨a_new, hmodM,
        hmodm⟩
      refine ⟨mulA A M (m k), a_new, ?_, ?_, ?_⟩
      · intro h0
        rcases (pa_mul_eq_zero_iff hPA).mp h0 with h1 | h2
        · exact hM_ne h1
        · exact hm_ne k h2
      · intro i hi_lt
        rw [pa_lt_succ_iff_le hPA] at hi_lt
        by_cases hik : i = k
        · subst hik
          refine ⟨⟨M, pa_mul_comm hPA (m i) M⟩, ?_, ?_⟩
          · intro hin
            have htar : target i = betaA A a b i := ite_eq_left hin
            change modA A a_new (m i) = betaA A a b i
            rw [hmodm, htar]
          · intro hin
            have hnot : ¬ ltA A i n := by rw [hin]; exact pa_lt_irrefl hPA n
            have htar : target i = x := ite_eq_right hnot
            change modA A a_new (m i) = x
            rw [hmodm, htar]
        · have hi_strict : ltA A i k := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_lt, hik⟩
          rcases h_old i hi_strict with ⟨hdvd_old, h1, h2⟩
          rcases hdvd_old with ⟨q, hq⟩
          have hmod_old : modA A a_new (m i) = modA A a_k (m i) := by
            have ha1 := pa_div_add_mod hPA a_new M hM_ne
            have ha2 := pa_div_add_mod hPA a_k M hM_ne
            rw [← hmodM] at ha2
            have hMq : M = mulA A q (m i) := hq.symm.trans (pa_mul_comm hPA (m i) q)
            have ha_eq : modA A a_new (m i) = modA A (modA A a_new M) (m i) := by
              have hdiv1 :
                a_new = addA A (modA A a_new M) (mulA A (mulA A (divA A a_new M) q) (m i)) := by
                have hm1 : mulA A (divA A a_new M) M = mulA A (mulA A (divA A a_new M) q) (m i) :=
                  by
                  rw [hMq, ← pa_mul_assoc hPA]
                calc a_new = addA A (mulA A M (divA A a_new M)) (modA A a_new M) := ha1
                  _ = addA A (modA A a_new M) (mulA A (divA A a_new M) M) := by
                        rw [pa_add_comm hPA, pa_mul_comm hPA M]
                  _ = addA A (modA A a_new M) (mulA A (mulA A (divA A a_new M) q) (m i)) := by
                        rw [hm1]
              conv_lhs => rw [hdiv1]
              exact pa_mod_add_mul_right hPA _ _ _
            have ha_eq2 : modA A a_k (m i) = modA A (modA A a_new M) (m i) := by
              have hdiv2 : a_k = addA A (modA A a_new M) (mulA A (mulA A (divA A a_k M) q) (m i)) :=
                by
                have hm2 : mulA A (divA A a_k M) M = mulA A (mulA A (divA A a_k M) q) (m i) := by
                  rw [hMq, ← pa_mul_assoc hPA]
                calc a_k = addA A (mulA A M (divA A a_k M)) (modA A a_new M) := ha2
                  _ = addA A (modA A a_new M) (mulA A (divA A a_k M) M) := by
                        rw [pa_add_comm hPA, pa_mul_comm hPA M]
                  _ = addA A (modA A a_new M) (mulA A (mulA A (divA A a_k M) q) (m i)) := by
                        rw [hm2]
              conv_lhs => rw [hdiv2]
              exact pa_mod_add_mul_right hPA _ _ _
            exact ha_eq.trans ha_eq2.symm
          refine ⟨pa_dvd_mul_left hPA (m i) M (m k) ⟨q, hq⟩, ?_, ?_⟩
          · intro hin
            change modA A a_new (m i) = betaA A a b i
            rw [hmod_old]; exact h1 hin
          · intro hin
            change modA A a_new (m i) = x
            rw [hmod_old]; exact h2 hin
      · intro j hj_ge hj_le
        rcases hj_ge with ⟨d, hd⟩
        have hk_lt_j : ltA A k j := ⟨d, by rw [← hd, pa_succ_add hPA, pa_add_succ hPA]⟩
        have hk_le_j : leA A k j := ⟨succA A d, by rw [← hd, pa_succ_add hPA, pa_add_succ hPA]⟩
        exact pa_coprime_mul_left hPA hM_ne (hm_ne j) (h_cop j hk_le_j hj_le)
          (hpair_coprime k j hk_lt_j hj_le)
  rcases hcrt (pa_le_refl hPA _) with ⟨_, a', _, h_all, _⟩
  refine ⟨a', b', fun i hi => ?_, ?_⟩
  · have hi' : ltA A i (succA A n) := pa_lt_of_lt_of_le hPA hi
      ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]⟩
    exact (h_all i hi').2.1 hi
  · have hn' : ltA A n (succA A n) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
    exact (h_all n hn').2.2 rfl

end BetaPA

end DivPairBeta

section ExtraPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_ofNat_le_iff {m n : ℕ} : leA A (ofNatA A m) (ofNatA A n) ↔ m ≤ n := by
  constructor
  · intro h
    by_cases heq : ofNatA A m = ofNatA A n
    · exact Nat.le_of_eq (pa_ofNat_inj hPA heq)
    · exact Nat.le_of_lt ((pa_ofNat_lt_iff hPA).mp ((pa_lt_iff_le_and_ne hPA).mpr ⟨h, heq⟩))
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨ofNatA A d, pa_ofNat_add hPA m d⟩

theorem pa_lt_of_lt_of_le' {x y z : A} (h1 : ltA A x y) (h2 : leA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, pa_succ_add hPA]⟩

theorem pa_lt_of_le_of_lt' {x y z : A} (h1 : leA A x y) (h2 : ltA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, ← pa_add_succ hPA]⟩

omit hPA in
theorem pa_le_add_self_right (x y : A) : leA A x (addA A x y) := ⟨y, rfl⟩

theorem pa_le_add_self_left (x y : A) : leA A y (addA A x y) := ⟨x, pa_add_comm hPA y x⟩

theorem pa_le_tri (n : A) : leA A n (triA A n) := by
  refine pa_induction hPA
    (Definable1.comp2 Definable2.le DefinableFun1.id (pa_definableFun1_tri hPA))
    (pa_zero_le hPA _) ?_ n
  intro m hm
  rw [pa_tri_succ hPA]
  rcases hm with ⟨d, hd⟩
  refine ⟨addA A d m, ?_⟩
  calc addA A (succA A m) (addA A d m)
      = addA A (addA A (succA A m) d) m := (pa_add_assoc hPA _ _ _).symm
    _ = addA A (succA A (addA A m d)) m := by rw [pa_succ_add hPA]
    _ = addA A (succA A (triA A m)) m := by rw [hd]
    _ = addA A (triA A m) (succA A m) := by rw [pa_succ_add hPA, ← pa_add_succ hPA]

theorem pa_left_le_cPair (x y : A) : leA A x (cPairA A x y) :=
  ⟨triA A (addA A x y), pa_add_comm hPA x _⟩

theorem pa_right_le_cPair (x y : A) : leA A y (cPairA A x y) := by
  have h1 : leA A y (addA A x y) := pa_le_add_self_left hPA x y
  have h2 : leA A (addA A x y) (triA A (addA A x y)) := pa_le_tri hPA _
  have h3 : leA A (triA A (addA A x y)) (cPairA A x y) := pa_le_add_self_right _ x
  exact pa_le_trans hPA h1 (pa_le_trans hPA h2 h3)

theorem pa_cPair_eq_zero_iff (x y : A) :
    cPairA A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A := by
  constructor
  · intro h
    have hx := pa_le_antisymm hPA (by rw [← h]; exact pa_left_le_cPair hPA x y) (pa_zero_le hPA x)
    have hy := pa_le_antisymm hPA (by rw [← h]; exact pa_right_le_cPair hPA x y) (pa_zero_le hPA y)
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    simp [cPairA, pa_add_zero hPA, pa_tri_zero hPA]

theorem pa_le_mul_self_left (k x : A) (hk : ltA A (zeroA A) k) : leA A x (mulA A k x) := by
  rcases hk with ⟨k', hk'⟩
  have hk_eq : k = succA A k' := by rw [← hk', pa_zero_add hPA]
  rw [hk_eq, pa_succ_mul hPA]
  exact pa_le_add_self_left hPA _ _

end ExtraPA

/-! ### Cantor pairing with the second coordinate added to the triangular number -/

section PairC

/-- Cantor pairing given by `tri (x + y) + y`. -/
noncomputable def pairC (A : Type) [L_arith.Structure A] (x y : A) : A :=
  cPairA A y x

/-- Cantor unpairing inverse to `pairC`. -/
noncomputable def unpairC (A : Type) [L_arith.Structure A] (z : A) : A × A :=
  (cSndA A z, cFstA A z)

noncomputable def fstC (A : Type) [L_arith.Structure A] (z : A) : A := (unpairC A z).1
noncomputable def sndC (A : Type) [L_arith.Structure A] (z : A) : A := (unpairC A z).2

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun2_pairC : DefinableFun2 A (pairC A) :=
  DefinableFun2.swap_args (pa_definableFun2_cPair hPA)

theorem pa_definableFun1_fstC : DefinableFun1 A (fstC A) :=
  pa_definableFun1_cSnd hPA

theorem pa_definableFun1_sndC : DefinableFun1 A (sndC A) :=
  pa_definableFun1_cFst hPA

theorem pa_unpairC_pairC (x y : A) : unpairC A (pairC A x y) = (x, y) := by
  simp only [unpairC, pairC, cSndA, cFstA, pa_cUnpair_cPair hPA]

theorem pa_fstC_pairC (x y : A) : fstC A (pairC A x y) = x :=
  (Prod.ext_iff.mp (pa_unpairC_pairC hPA x y)).1

theorem pa_sndC_pairC (x y : A) : sndC A (pairC A x y) = y :=
  (Prod.ext_iff.mp (pa_unpairC_pairC hPA x y)).2

theorem pa_pairC_unpairC (z : A) : pairC A (fstC A z) (sndC A z) = z :=
  pa_cPair_cUnpair hPA z

theorem pa_left_le_pairC (x y : A) : leA A x (pairC A x y) :=
  pa_right_le_cPair hPA y x

theorem pa_right_le_pairC (x y : A) : leA A y (pairC A x y) :=
  pa_left_le_cPair hPA y x

theorem pa_fstC_le (z : A) : leA A (fstC A z) z :=
  pa_cSnd_le hPA z

theorem pa_sndC_le (z : A) : leA A (sndC A z) z :=
  pa_cFst_le hPA z

end PairC

end Turing.ModelMachine.Sigma1
