/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.ClassicalProof.Arithmetic.Syntax
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring

/-! Arithmetic operations and first-order induction on the nominal carrier of an arithmetic
model. -/

@[expose] public section

namespace Turing.ClassicalProof.Arithmetic

/-! ## Section 1: Nominal Carrier `PAM M` and Isomorphism with `M` -/

/-- Nominal wrapper around the carrier of a first-order `PAModel M`, allowing `CommSemiring`,
`LinearOrder`, `-`, `/`, and `%` instances without creating instance diamonds on `ℕ`. -/
@[ext]
structure PAM (M : Type*) where
  /-- Underlying element of `M`. -/
  raw : M

namespace PAM

section Structure
variable {M : Type*} [PAStructure M]

instance : Zero (PAM M) := ⟨⟨PAStructure.zero⟩⟩
instance : One (PAM M) := ⟨⟨PAStructure.succ PAStructure.zero⟩⟩
instance : Add (PAM M) := ⟨fun a b ↦ ⟨PAStructure.add a.raw b.raw⟩⟩
instance : Mul (PAM M) := ⟨fun a b ↦ ⟨PAStructure.mul a.raw b.raw⟩⟩

/-- Successor operation on `PAM M`. -/
def succ (a : PAM M) : PAM M := ⟨PAStructure.succ a.raw⟩

instance : PAStructure (PAM M) where
  zero := 0
  succ := succ
  add := (· + ·)
  mul := (· * ·)

private theorem evalIn_raw (v : ℕ → PAM M) (t : PATerm) :
    (PATerm.evalIn v t).raw = PATerm.evalIn (fun x ↦ (v x).raw) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

theorem holdsIn_iff_raw (v : ℕ → PAM M) (φ : PAFormula) :
    PAFormula.HoldsIn v φ ↔ PAFormula.HoldsIn (fun x ↦ (v x).raw) φ := by
  induction φ generalizing v with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    simp only [PAFormula.HoldsIn, PAM.ext_iff, evalIn_raw]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ v) (ih₂ v)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ v) (ih₂ v)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ v) (ih₂ v)
  | all x _ ih =>
    constructor
    · intro h a
      have h' := (ih (Function.update v x ⟨a⟩)).mp (h ⟨a⟩)
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp h'
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · intro h a
      refine (ih (Function.update v x a)).mpr ?_
      have h' := h a.raw
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp h'
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
  | ex x _ ih =>
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a.raw, ?_⟩
      have h' := (ih (Function.update v x a)).mp ha
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp h'
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · rintro ⟨a, ha⟩
      refine ⟨⟨a⟩, (ih (Function.update v x ⟨a⟩)).mpr ?_⟩
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp ha
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]

end Structure

section Model
variable {M : Type*} [PAStructure M] [PAModel M]

instance : PAModel (PAM M) where
  zero_ne_succ a h := ArithmeticLaws.zero_ne_succ a.raw (congrArg PAM.raw h)
  succ_inj h := PAM.ext (ArithmeticLaws.succ_inj (congrArg PAM.raw h))
  add_zero a := PAM.ext (ArithmeticLaws.add_zero a.raw)
  add_succ a b := PAM.ext (ArithmeticLaws.add_succ a.raw b.raw)
  mul_zero a := PAM.ext (ArithmeticLaws.mul_zero a.raw)
  mul_succ a b := PAM.ext (ArithmeticLaws.mul_succ a.raw b.raw)
  ind x φ _ v h0 hs a := by
    let vr : ℕ → M := fun y ↦ (v y).raw
    have upd_eq : ∀ b : M,
        (fun y ↦ (Function.update v x ⟨b⟩ y).raw) = Function.update vr x b := by
      intro b
      funext y
      by_cases hyx : y = x
      · subst hyx; simp [vr]
      · simp [hyx, vr]
    have h0' : PAFormula.HoldsIn (Function.update vr x PAStructure.zero) φ := by
      have h0r := (holdsIn_iff_raw (Function.update v x 0) φ).mp h0
      change PAFormula.HoldsIn (fun y ↦ (Function.update v x ⟨PAStructure.zero⟩ y).raw) φ at h0r
      rwa [upd_eq PAStructure.zero] at h0r
    have hs' : ∀ b : M, PAFormula.HoldsIn (Function.update vr x b) φ →
        PAFormula.HoldsIn (Function.update vr x (PAStructure.succ b)) φ := by
      intro b hb
      have hb_pam : PAFormula.HoldsIn (Function.update v x ⟨b⟩) φ := by
        rw [holdsIn_iff_raw, upd_eq b]
        exact hb
      have hstep := (holdsIn_iff_raw (Function.update v x (succ ⟨b⟩)) φ).mp (hs ⟨b⟩ hb_pam)
      change PAFormula.HoldsIn (fun y ↦ (Function.update v x ⟨PAStructure.succ b⟩ y).raw) φ at hstep
      rwa [upd_eq (PAStructure.succ b)] at hstep
    have hres := FormulaInduction.ind (admitted := fun _ => True) x φ trivial vr h0' hs' a.raw
    rw [holdsIn_iff_raw]
    change PAFormula.HoldsIn (fun y ↦ (Function.update v x ⟨a.raw⟩ y).raw) φ
    rwa [upd_eq a.raw]

theorem succ_eq_add_one (a : PAM M) : succ a = a + 1 := by
  change PAStructure.succ a = PAStructure.add a (PAStructure.succ PAStructure.zero)
  rw [ArithmeticLaws.add_succ, ArithmeticLaws.add_zero]

theorem pam_add_zero (a : PAM M) : a + 0 = a := ArithmeticLaws.add_zero a
private theorem pam_add_succ (a b : PAM M) : a + succ b = succ (a + b) := ArithmeticLaws.add_succ a b
theorem pam_mul_zero (a : PAM M) : a * 0 = 0 := ArithmeticLaws.mul_zero a
private theorem pam_mul_succ (a b : PAM M) : a * succ b = a * b + a := ArithmeticLaws.mul_succ a b

/-- First-order induction on `PAM M` for any predicate equivalent to a `PAFormula`. -/
private theorem ind_pred {P : PAM M → Prop}
    (hdef : ∃ (x : ℕ) (φ : PAFormula) (v : ℕ → PAM M),
      ∀ a : PAM M, PAFormula.HoldsIn (Function.update v x a) φ ↔ P a)
    (h0 : P 0) (hs : ∀ a : PAM M, P a → P (a + 1)) :
    ∀ a : PAM M, P a := by
  rcases hdef with ⟨x, φ, v, hiff⟩
  intro a
  refine (hiff a).mp (FormulaInduction.ind (admitted := fun _ => True) x φ trivial v ((hiff 0).mpr h0) (fun b hb ↦ ?_) a)
  rw [show PAStructure.succ b = b + 1 from succ_eq_add_one b]
  exact (hiff (b + 1)).mpr (hs b ((hiff b).mp hb))

theorem pam_zero_add (a : PAM M) : 0 + a = a := by
  refine ind_pred (P := fun b : PAM M ↦ 0 + b = b)
    ⟨0, .eq (.add .zero (.var 0)) (.var 0), fun _ ↦ 0, fun b ↦ ?_⟩
    (pam_add_zero 0) (fun b ih ↦ ?_) a
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [← succ_eq_add_one, pam_add_succ, ih]

private theorem pam_succ_add (a b : PAM M) : succ a + b = succ (a + b) := by
  refine ind_pred (P := fun c : PAM M ↦ succ a + c = succ (a + c))
    ⟨0, .eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0))),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_add_succ, pam_add_succ, ih]

theorem pam_add_comm (a b : PAM M) : a + b = b + a := by
  refine ind_pred (P := fun c : PAM M ↦ a + c = c + a)
    ⟨0, .eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_zero_add]
  · rw [← succ_eq_add_one, pam_add_succ, pam_succ_add, ih]

theorem pam_add_assoc (a b c : PAM M) : a + b + c = a + (b + c) := by
  refine ind_pred (P := fun d : PAM M ↦ a + b + d = a + (b + d))
    ⟨0, .eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))),
      fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩ ?_ (fun d ih ↦ ?_) c
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_add_succ, pam_add_succ, pam_add_succ, ih]

theorem pam_zero_mul (a : PAM M) : 0 * a = 0 := by
  refine ind_pred (P := fun b : PAM M ↦ 0 * b = 0)
    ⟨0, .eq (.mul .zero (.var 0)) .zero, fun _ ↦ 0, fun b ↦ ?_⟩
    (pam_mul_zero 0) (fun b ih ↦ ?_) a
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [← succ_eq_add_one, pam_mul_succ, ih, pam_add_zero]

private theorem pam_succ_mul (a b : PAM M) : succ a * b = a * b + b := by
  refine ind_pred (P := fun c : PAM M ↦ succ a * c = a * c + c)
    ⟨0, .eq (.mul (.succ (.var 1)) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_mul_zero, pam_mul_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_mul_succ, pam_mul_succ, ih, succ_eq_add_one a, succ_eq_add_one c]
    calc a * c + c + (a + 1)
      _ = a * c + (c + (a + 1)) := pam_add_assoc _ _ _
      _ = a * c + (a + (c + 1)) := by
          rw [← pam_add_assoc c a 1, pam_add_comm c a, pam_add_assoc a c 1]
      _ = a * c + a + (c + 1) := (pam_add_assoc _ _ _).symm

theorem pam_mul_comm (a b : PAM M) : a * b = b * a := by
  refine ind_pred (P := fun c : PAM M ↦ a * c = c * a)
    ⟨0, .eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_mul_zero, pam_zero_mul]
  · rw [← succ_eq_add_one, pam_mul_succ, pam_succ_mul, ih]

theorem pam_left_distrib (a b c : PAM M) : a * (b + c) = a * b + a * c := by
  refine ind_pred (P := fun d : PAM M ↦ a * (b + d) = a * b + a * d)
    ⟨0, .eq (.mul (.var 1) (.add (.var 2) (.var 0)))
      (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))),
      fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩ ?_ (fun d ih ↦ ?_) c
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_mul_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_add_succ, pam_mul_succ, pam_mul_succ, ih, pam_add_assoc]

theorem pam_right_distrib (a b c : PAM M) : (a + b) * c = a * c + b * c := by
  rw [pam_mul_comm, pam_left_distrib, pam_mul_comm c a, pam_mul_comm c b]

theorem pam_mul_assoc (a b c : PAM M) : a * b * c = a * (b * c) := by
  refine ind_pred (P := fun d : PAM M ↦ a * b * d = a * (b * d))
    ⟨0, .eq (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))),
      fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩ ?_ (fun d ih ↦ ?_) c
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_mul_zero, pam_mul_zero, pam_mul_zero]
  · rw [← succ_eq_add_one, pam_mul_succ, pam_mul_succ, pam_left_distrib, ih]

theorem pam_mul_one (a : PAM M) : a * 1 = a := by
  change a * succ 0 = a
  rw [pam_mul_succ, pam_mul_zero, pam_zero_add]

theorem pam_one_mul (a : PAM M) : 1 * a = a := by
  rw [pam_mul_comm, pam_mul_one]

/-- Standard natural cast into `PAM M`. -/
def ofNat (n : ℕ) : PAM M :=
  match n with
  | 0 => 0
  | n + 1 => ofNat n + 1

instance : CommSemiring (PAM M) where
  add := (· + ·)
  add_assoc := pam_add_assoc
  zero := 0
  zero_add := pam_zero_add
  add_zero := pam_add_zero
  nsmul := nsmulRec
  add_comm := pam_add_comm
  mul := (· * ·)
  left_distrib := pam_left_distrib
  right_distrib := pam_right_distrib
  zero_mul := pam_zero_mul
  mul_zero := pam_mul_zero
  mul_assoc := pam_mul_assoc
  one := 1
  one_mul := pam_one_mul
  mul_one := pam_mul_one
  natCast := ofNat
  natCast_zero := rfl
  natCast_succ _ := rfl
  npow := npowRec
  mul_comm := pam_mul_comm

omit [PAModel M] in

omit [PAModel M] in
@[simp]
theorem evalIn_var (v : ℕ → PAM M) (x : ℕ) : PATerm.evalIn v (.var x) = v x := rfl

@[simp]
theorem evalIn_succ (v : ℕ → PAM M) (t : PATerm) :
    PATerm.evalIn v (.succ t) = PATerm.evalIn v t + 1 :=
  succ_eq_add_one (PATerm.evalIn v t)

omit [PAModel M] in
@[simp]
theorem evalIn_add (v : ℕ → PAM M) (t₁ t₂ : PATerm) :
    PATerm.evalIn v (.add t₁ t₂) = PATerm.evalIn v t₁ + PATerm.evalIn v t₂ := rfl

omit [PAModel M] in
@[simp]
theorem evalIn_zero (v : ℕ → PAM M) : PATerm.evalIn v .zero = 0 := rfl

omit [PAModel M] in
@[simp]
theorem evalIn_mul (v : ℕ → PAM M) (t₁ t₂ : PATerm) :
    PATerm.evalIn v (.mul t₁ t₂) = PATerm.evalIn v t₁ * PATerm.evalIn v t₂ := rfl

@[simp]
theorem evalIn_ofNat (v : ℕ → PAM M) (n : ℕ) :
    PATerm.evalIn v (.ofNat n) = (n : PAM M) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PATerm.ofNat, ih]

/-- Every element of `PAM M` is either `0` or a successor `b + 1`. -/
theorem eq_zero_or_exists_succ (a : PAM M) : a = 0 ∨ ∃ b : PAM M, a = b + 1 := by
  refine ind_pred (P := fun c : PAM M ↦ c = 0 ∨ ∃ b : PAM M, c = b + 1)
    ⟨0, .or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))),
      fun _ ↦ 0, fun c ↦ ?_⟩ (Or.inl rfl) (fun c _ ↦ Or.inr ⟨c, rfl⟩) a
  simp [PAFormula.HoldsIn]

theorem add_one_ne_zero (a : PAM M) : a + 1 ≠ 0 := by
  rw [← succ_eq_add_one]
  exact ArithmeticLaws.zero_ne_succ a

theorem add_right_inj_pam {a b : PAM M} (c : PAM M) : a + c = b + c ↔ a = b := by
  refine ⟨?_, fun h ↦ h ▸ rfl⟩
  refine ind_pred (P := fun d ↦ a + d = b + d → a = b)
    ⟨0, .imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0)))
      (.eq (.var 1) (.var 2)), fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩
    (fun h ↦ by simpa using h) (fun d ih h ↦ ?_) c
  · simp [PAFormula.HoldsIn]
  · have h' : succ (a + d) = succ (b + d) := by
      rw [succ_eq_add_one, succ_eq_add_one, add_assoc, add_assoc]
      exact h
    exact ih (ArithmeticLaws.succ_inj h')

theorem add_left_inj_pam {a b : PAM M} (c : PAM M) : c + a = c + b ↔ a = b := by
  rw [add_comm c a, add_comm c b]
  exact add_right_inj_pam c

theorem add_eq_zero_iff_pam {a b : PAM M} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, add_zero]⟩
  rcases eq_zero_or_exists_succ b with rfl | ⟨b', rfl⟩
  · rw [add_zero] at h
    exact ⟨h, rfl⟩
  · rw [← add_assoc] at h
    exact absurd h (add_one_ne_zero (a + b'))

/-! ## Section 2: Total Linear Order, Truncated Subtraction, and `ℕ` Embedding -/

instance : LE (PAM M) := ⟨fun a b ↦ ∃ k : PAM M, a + k = b⟩
instance : LT (PAM M) := ⟨fun a b ↦ a + 1 ≤ b⟩

omit [PAModel M] in

omit [PAModel M] in

omit [PAModel M] in
private theorem evalIn_update_of_freshVar_le (v : ℕ → PAM M) {t : PATerm} {x : ℕ} (a : PAM M)
    (h : t.freshVar ≤ x) : PATerm.evalIn (Function.update v x a) t = PATerm.evalIn v t :=
  evalIn_update_of_hasVar_false v a (hasVar_false_of_freshVar_le h)

omit [PAModel M] in
private theorem paLe_holdsIn_iff (v : ℕ → PAM M) (a b : PATerm) :
    PAFormula.HoldsIn v (paLe a b) ↔ PATerm.evalIn v a ≤ PATerm.evalIn v b := by
  unfold paLe
  set k := max a.freshVar b.freshVar
  have ha : a.freshVar ≤ k := Nat.le_max_left _ _
  have hb : b.freshVar ≤ k := Nat.le_max_right _ _
  simp only [PAFormula.HoldsIn, evalIn_add, evalIn_var,
    evalIn_update_of_freshVar_le v _ ha, evalIn_update_of_freshVar_le v _ hb,
    Function.update_self]
  rfl

private theorem paLt_holdsIn_iff (v : ℕ → PAM M) (a b : PATerm) :
    PAFormula.HoldsIn v (paLt a b) ↔ PATerm.evalIn v a < PATerm.evalIn v b := by
  unfold paLt
  rw [paLe_holdsIn_iff, evalIn_succ]
  rfl

theorem pam_le_refl (a : PAM M) : a ≤ a := ⟨0, add_zero a⟩

theorem pam_le_trans {a b c : PAM M} : a ≤ b → b ≤ c → a ≤ c := by
  rintro ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, (add_assoc a k₁ k₂).symm⟩

theorem pam_le_antisymm {a b : PAM M} : a ≤ b → b ≤ a → a = b := by
  rintro ⟨k₁, rfl⟩ ⟨k₂, h⟩
  have hk : a + (k₁ + k₂) = a + 0 := by rw [← add_assoc, h, add_zero]
  have h0 : k₁ + k₂ = 0 := (add_left_inj_pam a).mp hk
  rw [(add_eq_zero_iff_pam.mp h0).1, add_zero]

theorem zero_le_pam (a : PAM M) : 0 ≤ a := ⟨a, zero_add a⟩

theorem pam_le_total (a b : PAM M) : a ≤ b ∨ b ≤ a := by
  refine ind_pred (P := fun c : PAM M ↦ a ≤ c ∨ c ≤ a)
    ⟨0, .or (paLe (.var 1) (.var 0)) (paLe (.var 0) (.var 1)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ (Or.inr (zero_le_pam a)) (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, paLe_holdsIn_iff]
  · rcases ih with ⟨k, rfl⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k + 1, by ring⟩
    · rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
      · rw [add_zero] at hk
        subst hk
        exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨k', by rw [← hk]; ring⟩

theorem pam_lt_iff_le_not_ge (a b : PAM M) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨1 + k, by ring⟩, ?_⟩
    rintro ⟨m, hm⟩
    have h0 : a + ((k + m) + 1) = a + 0 := by
      calc a + ((k + m) + 1)
        _ = a + 1 + k + m := by ring
        _ = a := hm
        _ = a + 0 := (add_zero a).symm
    exact add_one_ne_zero (k + m) ((add_left_inj_pam a).mp h0)
  · rintro ⟨⟨k, rfl⟩, hnot⟩
    rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
    · rw [add_zero] at hnot
      exact absurd (pam_le_refl a) hnot
    · exact ⟨k', by ring⟩

noncomputable instance : LinearOrder (PAM M) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := pam_le_refl
  le_trans := @pam_le_trans M _ _
  lt_iff_le_not_ge := pam_lt_iff_le_not_ge
  le_antisymm := @pam_le_antisymm M _ _
  le_total := pam_le_total
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

@[simp]
theorem not_lt_zero_pam (a : PAM M) : ¬ a < 0 :=
  not_lt_of_ge (zero_le_pam a)

theorem le_zero_iff_pam {a : PAM M} : a ≤ 0 ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le_pam a), fun h ↦ h ▸ le_rfl⟩

private theorem pos_iff_ne_zero_pam {a : PAM M} : 0 < a ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    exact lt_irrefl 0 h
  · intro h
    rcases eq_zero_or_exists_succ a with rfl | ⟨b, rfl⟩
    · exact absurd rfl h
    · exact ⟨b, by ring⟩

@[simp]
theorem lt_succ_self_pam (a : PAM M) : a < a + 1 :=
  ⟨0, add_zero (a + 1)⟩

theorem lt_add_one_iff_le {a b : PAM M} : a < b + 1 ↔ a ≤ b := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (add_right_inj_pam 1).mp (by rw [← hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

private theorem le_add_one_iff {a b : PAM M} : a ≤ b + 1 ↔ a ≤ b ∨ a = b + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
    · rw [add_zero] at hk
      exact Or.inr hk
    · exact Or.inl ⟨k', (add_right_inj_pam 1).mp (by rw [← hk]; ring)⟩
  · rintro (⟨k, rfl⟩ | rfl)
    · exact ⟨k + 1, by ring⟩
    · exact le_rfl

theorem add_lt_add_left_pam {a b : PAM M} (h : a < b) (c : PAM M) : c + a < c + b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k, by ring⟩

omit [PAModel M] in
theorem le_add_right_pam (a b : PAM M) : a ≤ a + b := ⟨b, rfl⟩
private theorem le_add_left_pam (a b : PAM M) : a ≤ b + a := ⟨b, add_comm a b⟩

private theorem mul_le_mul_pam {a b c d : PAM M} (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  exact ⟨a * k₂ + k₁ * c + k₁ * k₂, by ring⟩

private theorem mul_lt_mul_of_pos_left_pam {a b c : PAM M} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by
  rcases h with ⟨k, rfl⟩
  rcases eq_zero_or_exists_succ c with rfl | ⟨c', rfl⟩
  · exact absurd rfl (ne_of_gt hc)
  · exact ⟨c' + (c' + 1) * k, by ring⟩

theorem mul_left_cancel_pam {a b c : PAM M} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hc_pos : 0 < c := pos_iff_ne_zero_pam.mpr hc
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (mul_lt_mul_of_pos_left_pam hlt hc_pos))
  · rfl
  · exact absurd h (ne_of_gt (mul_lt_mul_of_pos_left_pam hgt hc_pos))

/-- Truncated subtraction on `PAM M`: returns the unique `k` with `b + k = a` when `b ≤ a`,
and `0` otherwise. -/
noncomputable instance : Sub (PAM M) :=
  ⟨fun a b ↦ if h : b ≤ a then Classical.choose h else 0⟩

theorem add_sub_of_le_pam {a b : PAM M} (h : b ≤ a) : b + (a - b) = a := by
  change b + (if h' : b ≤ a then Classical.choose h' else 0) = a
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

private theorem sub_add_cancel_pam {a b : PAM M} (h : b ≤ a) : a - b + b = a := by
  rw [add_comm]
  exact add_sub_of_le_pam h

theorem sub_eq_iff_eq_add_pam {a b c : PAM M} (h : b ≤ a) : a - b = c ↔ a = b + c := by
  constructor
  · rintro rfl
    exact (add_sub_of_le_pam h).symm
  · intro heq
    exact (add_left_inj_pam b).mp (by rw [add_sub_of_le_pam h, heq])

@[simp]
theorem add_sub_cancel_right_pam (a b : PAM M) : a + b - b = a := by
  rw [sub_eq_iff_eq_add_pam (le_add_left_pam b a), add_comm]

theorem sub_eq_zero_of_le_pam {a b : PAM M} (h : a ≤ b) : a - b = 0 := by
  by_cases hba : b ≤ a
  · have hab : a = b := le_antisymm h hba
    subst hab
    exact (sub_eq_iff_eq_add_pam le_rfl).mpr (add_zero a).symm
  · change (if h' : b ≤ a then Classical.choose h' else 0) = 0
    exact dite_eq_right_of_eq_false (eq_false hba)

/-- Initial-segment property: any element of `PAM M` strictly below a standard numeral `(n : PAM M)`
is itself a standard numeral `(k : PAM M)` with `k < n`. -/
theorem lt_natCast_iff {a : PAM M} {n : ℕ} :
    a < (n : PAM M) ↔ ∃ k : ℕ, k < n ∧ a = (k : PAM M) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, not_lt_zero_pam, Nat.not_lt_zero, false_and, exists_false]
  | succ n ih =>
    rw [Nat.cast_succ, lt_add_one_iff_le, le_iff_lt_or_eq, ih]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, rfl⟩
      · exact Or.inr rfl

@[simp]
theorem natCast_lt_iff {m n : ℕ} : (m : PAM M) < (n : PAM M) ↔ m < n := by
  constructor
  · intro h
    obtain ⟨k, hk, heq⟩ := lt_natCast_iff.mp h
    by_contra hge
    have hle : (n : PAM M) ≤ (m : PAM M) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
      rw [Nat.cast_add]
      exact le_add_right_pam _ _
    exact not_lt_of_ge hle h
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact ⟨(d : PAM M), by ring⟩

@[simp]
theorem natCast_le_iff {m n : ℕ} : (m : PAM M) ≤ (n : PAM M) ↔ m ≤ n := by
  rw [← not_lt, ← Nat.not_lt, natCast_lt_iff]

@[simp]
theorem natCast_inj_pam {m n : ℕ} : (m : PAM M) = (n : PAM M) ↔ m = n := by
  constructor
  · intro h
    exact Nat.le_antisymm (natCast_le_iff.mp (le_of_eq h)) (natCast_le_iff.mp (le_of_eq h.symm))
  · rintro rfl; rfl

theorem zero_lt_one_pam : (0 : PAM M) < 1 := by
  simpa using (natCast_lt_iff (M := M) (m := 0) (n := 1)).mpr (by decide)

private theorem zero_lt_two_pam : (0 : PAM M) < 2 := by
  simpa using (natCast_lt_iff (M := M) (m := 0) (n := 2)).mpr (by decide)

theorem one_ne_zero_pam : (1 : PAM M) ≠ 0 :=
  ne_of_gt zero_lt_one_pam

theorem two_ne_zero_pam : (2 : PAM M) ≠ 0 :=
  ne_of_gt zero_lt_two_pam

omit [PAStructure M] [PAModel M] in
private theorem hasFree_false_of_maxVar_le_pam {φ : PAFormula} {w : ℕ} (h : φ.maxVar ≤ w) :
    φ.hasFree w = false := by
  induction φ with
  | bot => rfl
  | eq t₁ t₂ =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.hasFree, hasVar_false_of_freshVar_le h.1, hasVar_false_of_freshVar_le h.2]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.hasFree, ih₁ h.1, ih₂ h.2]
  | all _ _ ih | ex _ _ ih =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.hasFree, ih h.2]

omit [PAStructure M] [PAModel M] in
private theorem freeFor_var_of_maxVar_le_pam {φ : PAFormula} {x w : ℕ} (h : φ.maxVar ≤ w) :
    φ.freeFor x (.var w) = true := by
  induction φ with
  | bot | eq _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.freeFor, ih₁ h.1, ih₂ h.2]
  | all z _ ih | ex z _ ih =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    have hwz : w ≠ z := by omega
    simp [PAFormula.freeFor, PATerm.hasVar, hwz, ih h.2]

/-- Strong first-order induction on `PAM M` for any predicate equivalent to a `PAFormula`. -/
private theorem strong_ind_pred {P : PAM M → Prop}
    (hdef : ∃ (x : ℕ) (φ : PAFormula) (v : ℕ → PAM M),
      ∀ a : PAM M, PAFormula.HoldsIn (Function.update v x a) φ ↔ P a)
    (hstep : ∀ a : PAM M, (∀ b < a, P b) → P a) :
    ∀ a : PAM M, P a := by
  rcases hdef with ⟨x, φ, v, hiff⟩
  let y := max (x + 1) φ.maxVar
  have hyx : y ≠ x := by omega
  have hmax : φ.maxVar ≤ y := Nat.le_max_right _ _
  have hf_xy : φ.freeFor x (.var y) = true := freeFor_var_of_maxVar_le_pam hmax
  have hno_y : φ.hasFree y = false := hasFree_false_of_maxVar_le_pam hmax
  let ψ : PAFormula := .all y (.imp (paLe (.var y) (.var x)) (φ.subst x (.var y)))
  have hψ : ∀ n : PAM M,
      PAFormula.HoldsIn (Function.update v x n) ψ ↔ ∀ b ≤ n, P b := by
    intro n
    simp only [ψ, PAFormula.HoldsIn]
    refine forall_congr' fun b ↦ ?_
    set u := Function.update (Function.update v x n) y b
    have hu_y : u y = b := by simp [u]
    have hu_x : u x = n := by simp [u, hyx.symm]
    have hsub := holdsIn_subst u hf_xy
    have heq_u : Function.update u x (PATerm.evalIn u (.var y)) =
        Function.update (Function.update v y b) x b := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [u]
      · by_cases hzy : z = y
        · subst hzy; simp [u, hzx]
        · simp [u, hzx, hzy]
    have hy_drop : PAFormula.HoldsIn (Function.update (Function.update v y b) x b) φ ↔
        PAFormula.HoldsIn (Function.update v x b) φ := by
      rw [Function.update_comm hyx]
      exact holdsIn_update_of_hasFree_false _ b hno_y
    rw [paLe_holdsIn_iff, evalIn_var, evalIn_var, hu_y, hu_x, hsub, heq_u, hy_drop, hiff b]
  have hall : ∀ n : PAM M, ∀ b ≤ n, P b := by
    refine ind_pred (P := fun n ↦ ∀ b ≤ n, P b) ⟨x, ψ, v, hψ⟩ ?_ ?_
    · intro b hb
      rw [le_zero_iff_pam.mp hb]
      exact hstep 0 fun c hc ↦ absurd hc (not_lt_zero_pam c)
    · intro n ih b hb
      rcases le_iff_lt_or_eq.mp hb with hlt | rfl
      · exact ih b (lt_add_one_iff_le.mp hlt)
      · exact hstep (n + 1) fun c hc ↦ ih c (lt_add_one_iff_le.mp hc)
  exact fun a ↦ hall a a le_rfl

/-! ## Section 3: Euclidean Division, Parity, and Binary Half-Tapes -/

theorem div_mod_exists {b : PAM M} (hb : 0 < b) (a : PAM M) :
    ∃ q r : PAM M, a = b * q + r ∧ r < b := by
  refine ind_pred (P := fun c ↦ ∃ q r : PAM M, c = b * q + r ∧ r < b)
    ⟨0, .ex 2 (.ex 3 (.and (.eq (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
      (paLt (.var 3) (.var 1)))),
      fun | 1 => b | _ => 0, fun c ↦ ?_⟩ ⟨0, 0, by simp, hb⟩ (fun c ih ↦ ?_) a
  · simp [PAFormula.HoldsIn, paLt_holdsIn_iff]
  · rcases ih with ⟨q, r, rfl, hr⟩
    by_cases hrb : r + 1 = b
    · exact ⟨q + 1, 0, by rw [← hrb]; ring, hb⟩
    · refine ⟨q, r + 1, by ring, ?_⟩
      exact lt_of_le_of_ne hr hrb

private theorem div_mod_unique {b q₁ r₁ q₂ r₂ : PAM M} (hr₁ : r₁ < b) (hr₂ : r₂ < b)
    (h : b * q₁ + r₁ = b * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · rcases hlt with ⟨k, rfl⟩
      rcases hr₁ with ⟨m, hm⟩
      have hbad : b * q₁ + r₁ + (m + 1 + b * k + r₂) = b * q₁ + r₁ + 0 := by
        calc b * q₁ + r₁ + (m + 1 + b * k + r₂)
          _ = b * q₁ + (r₁ + 1 + m) + b * k + r₂ := by ring
          _ = b * q₁ + b + b * k + r₂ := by rw [hm]
          _ = b * (q₁ + 1 + k) + r₂ := by ring
          _ = b * q₁ + r₁ := h.symm
          _ = b * q₁ + r₁ + 0 := (add_zero _).symm
      have h0 : m + b * k + r₂ + 1 = 0 := by
        have := (add_left_inj_pam (b * q₁ + r₁)).mp hbad
        rw [show m + b * k + r₂ + 1 = m + 1 + b * k + r₂ by ring]
        exact this
      exact absurd h0 (add_one_ne_zero _)
    · rfl
    · rcases hgt with ⟨k, rfl⟩
      rcases hr₂ with ⟨m, hm⟩
      have hbad : b * q₂ + r₂ + (m + 1 + b * k + r₁) = b * q₂ + r₂ + 0 := by
        calc b * q₂ + r₂ + (m + 1 + b * k + r₁)
          _ = b * q₂ + (r₂ + 1 + m) + b * k + r₁ := by ring
          _ = b * q₂ + b + b * k + r₁ := by rw [hm]
          _ = b * (q₂ + 1 + k) + r₁ := by ring
          _ = b * q₂ + r₂ := h
          _ = b * q₂ + r₂ + 0 := (add_zero _).symm
      have h0 : m + b * k + r₁ + 1 = 0 := by
        have := (add_left_inj_pam (b * q₂ + r₂)).mp hbad
        rw [show m + b * k + r₁ + 1 = m + 1 + b * k + r₁ by ring]
        exact this
      exact absurd h0 (add_one_ne_zero _)
  subst hq
  exact ⟨rfl, (add_left_inj_pam (b * q₁)).mp h⟩

noncomputable instance : Div (PAM M) :=
  ⟨fun a b ↦ if hb : 0 < b then Classical.choose (div_mod_exists hb a) else 0⟩

noncomputable instance : Mod (PAM M) :=
  ⟨fun a b ↦ if hb : 0 < b then
    Classical.choose (Classical.choose_spec (div_mod_exists hb a)) else a⟩

theorem div_add_mod_pam (a b : PAM M) : b * (a / b) + a % b = a := by
  by_cases hb : 0 < b
  · have hq : a / b = Classical.choose (div_mod_exists hb a) :=
      dite_eq_left_of_eq_true (eq_true hb)
    have hr : a % b = Classical.choose (Classical.choose_spec (div_mod_exists hb a)) :=
      dite_eq_left_of_eq_true (eq_true hb)
    rw [hq, hr]
    exact (Classical.choose_spec (Classical.choose_spec (div_mod_exists hb a))).1.symm
  · have h0 : b = 0 := le_zero_iff_pam.mp (le_of_not_gt hb)
    subst h0
    have hr : a % (0 : PAM M) = a := dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))
    rw [hr, zero_mul, zero_add]

theorem mod_lt_pam (a : PAM M) {b : PAM M} (hb : 0 < b) : a % b < b := by
  have hr : a % b = Classical.choose (Classical.choose_spec (div_mod_exists hb a)) :=
    dite_eq_left_of_eq_true (eq_true hb)
  rw [hr]
  exact (Classical.choose_spec (Classical.choose_spec (div_mod_exists hb a))).2

theorem div_mod_eq_iff {a b q r : PAM M} (hr : r < b) :
    a / b = q ∧ a % b = r ↔ a = b * q + r := by
  have hb : 0 < b := lt_of_le_of_lt (zero_le_pam r) hr
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (div_add_mod_pam a b).symm
  · intro ha
    exact div_mod_unique (mod_lt_pam a hb) hr (by rw [div_add_mod_pam, ha])

/-- Low bit (`Fin 2`) of an element of `PAM M`. -/
noncomputable def mBit (a : PAM M) : Fin 2 :=
  if a % 2 = 0 then 0 else 1

private theorem mod_two_eq_zero_or_one (a : PAM M) : a % 2 = 0 ∨ a % 2 = 1 := by
  have hlt : a % 2 < ((2 : ℕ) : PAM M) := by simpa using mod_lt_pam a zero_lt_two_pam
  obtain ⟨k, hk, heq⟩ := lt_natCast_iff.mp hlt
  rcases k with _ | _ | k
  · exact Or.inl (by simpa using heq)
  · exact Or.inr (by simpa using heq)
  · omega

/-! ## Section 4: Bijective Cantor Pairing `mPair` / `mUnpair` -/

private theorem two_dvd_mul_succ_pam (s : PAM M) : ∃ k : PAM M, s * (s + 1) = 2 * k := by
  have hs := div_add_mod_pam s 2
  rcases mod_two_eq_zero_or_one s with h0 | h1
  · refine ⟨(s / 2) * (2 * (s / 2) + 1), ?_⟩
    rw [h0, add_zero] at hs
    conv_lhs => rw [← hs]
    ring
  · refine ⟨(2 * (s / 2) + 1) * (s / 2 + 1), ?_⟩
    rw [h1] at hs
    conv_lhs => rw [← hs]
    ring

/-- Cantor pairing $x + \frac{(x + y)(x + y + 1)}{2}$ on `PAM M`. -/
noncomputable def mPair (x y : PAM M) : PAM M :=
  x + ((x + y) * (x + y + 1)) / 2

theorem two_mul_mPair (x y : PAM M) :
    2 * mPair x y = 2 * x + (x + y) * (x + y + 1) := by
  obtain ⟨k, hk⟩ := two_dvd_mul_succ_pam (x + y)
  have hdiv : ((x + y) * (x + y + 1)) / 2 = k :=
    ((div_mod_eq_iff (r := 0) zero_lt_two_pam).mpr (by rw [hk, add_zero])).1
  unfold mPair
  rw [hdiv, hk]
  ring

@[simp]
theorem mPair_zero_zero : mPair (0 : PAM M) 0 = 0 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_mPair]
  ring

private theorem paCantorPairEq_holdsIn_iff (v : ℕ → PAM M) (x y z : PATerm) :
    PAFormula.HoldsIn v (paCantorPairEq x y z) ↔
      PATerm.evalIn v z = mPair (PATerm.evalIn v x) (PATerm.evalIn v y) := by
  unfold paCantorPairEq
  simp only [PAFormula.HoldsIn, evalIn_mul, evalIn_add, evalIn_succ, evalIn_ofNat, Nat.cast_ofNat]
  rw [← two_mul_mPair]
  exact ⟨mul_left_cancel_pam two_ne_zero_pam, fun h ↦ h ▸ rfl⟩

theorem mPair_injective {x₁ y₁ x₂ y₂ : PAM M} (h : mPair x₁ y₁ = mPair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h2 : 2 * x₁ + (x₁ + y₁) * (x₁ + y₁ + 1) = 2 * x₂ + (x₂ + y₂) * (x₂ + y₂ + 1) := by
    rw [← two_mul_mPair, ← two_mul_mPair, h]
  have hnotlt : ∀ {a₁ b₁ a₂ b₂ : PAM M},
      2 * a₁ + (a₁ + b₁) * (a₁ + b₁ + 1) = 2 * a₂ + (a₂ + b₂) * (a₂ + b₂ + 1) →
      ¬ (a₁ + b₁ < a₂ + b₂) := by
    intro a₁ b₁ a₂ b₂ heq hlt
    rcases hlt with ⟨d, hd⟩
    have hexp : 2 * a₂ + (a₂ + b₂) * (a₂ + b₂ + 1) =
        (2 * a₁ + (a₁ + b₁) * (a₁ + b₁ + 1)) +
          ((2 * a₂ + 2 * b₁ + (2 * (a₁ + b₁) + 3 + d) * d + 1) + 1) := by
      rw [← hd]
      ring
    rw [heq] at hexp
    have h0 : (2 * a₂ + 2 * b₁ + (2 * (a₁ + b₁) + 3 + d) * d + 1) + 1 = 0 :=
      (add_left_inj_pam (2 * a₂ + (a₂ + b₂) * (a₂ + b₂ + 1))).mp
        (by rw [← hexp, add_zero])
    exact add_one_ne_zero _ h0
  have hs : x₁ + y₁ = x₂ + y₂ :=
    le_antisymm (le_of_not_gt (hnotlt h2.symm)) (le_of_not_gt (hnotlt h2))
  rw [hs] at h2
  have hx2 : 2 * x₁ = 2 * x₂ := (add_right_inj_pam _).mp h2
  have hx : x₁ = x₂ := mul_left_cancel_pam two_ne_zero_pam hx2
  subst hx
  exact ⟨rfl, (add_left_inj_pam x₁).mp hs⟩

theorem mPair_surjective (z : PAM M) : ∃ x y : PAM M, mPair x y = z := by
  refine ind_pred (P := fun w ↦ ∃ x y : PAM M, mPair x y = w)
    ⟨0, .ex 1 (.ex 2 (paCantorPairEq (.var 1) (.var 2) (.var 0))),
      fun _ ↦ 0, fun w ↦ ?_⟩ ⟨0, 0, mPair_zero_zero⟩ (fun w ih ↦ ?_) z
  · simp only [PAFormula.HoldsIn, paCantorPairEq_holdsIn_iff, evalIn_var]
    refine exists_congr fun x ↦ exists_congr fun y ↦ ?_
    simp [eq_comm]
  · rcases ih with ⟨x, y, rfl⟩
    rcases eq_zero_or_exists_succ y with rfl | ⟨y₀, rfl⟩
    · refine ⟨0, x + 1, ?_⟩
      apply mul_left_cancel_pam two_ne_zero_pam
      rw [mul_add, two_mul_mPair, two_mul_mPair]
      ring
    · refine ⟨x + 1, y₀, ?_⟩
      apply mul_left_cancel_pam two_ne_zero_pam
      rw [mul_add, two_mul_mPair, two_mul_mPair]
      ring

/-- Inverse Cantor unpairing on `PAM M`. -/
noncomputable def mUnpair (z : PAM M) : PAM M × PAM M :=
  (Classical.choose (mPair_surjective z),
   Classical.choose (Classical.choose_spec (mPair_surjective z)))

@[simp]
theorem mPair_mUnpair (z : PAM M) : mPair (mUnpair z).1 (mUnpair z).2 = z :=
  Classical.choose_spec (Classical.choose_spec (mPair_surjective z))

@[simp]
theorem mUnpair_mPair (x y : PAM M) : mUnpair (mPair x y) = (x, y) := by
  obtain ⟨hx, hy⟩ := mPair_injective (mPair_mUnpair (mPair x y))
  exact Prod.ext hx hy

theorem le_mPair_left (x y : PAM M) : x ≤ mPair x y :=
  ⟨((x + y) * (x + y + 1)) / 2, rfl⟩

private theorem mul_le_mul_iff_of_pos_left_pam {a b c : PAM M} (hc : 0 < c) :
    c * a ≤ c * b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_pam le_rfl h⟩
  by_contra hnot
  exact not_lt_of_ge h (mul_lt_mul_of_pos_left_pam (lt_of_not_ge hnot) hc)

theorem le_mPair_right (x y : PAM M) : y ≤ mPair x y := by
  rcases eq_zero_or_exists_succ y with rfl | ⟨y', rfl⟩
  · exact zero_le_pam _
  · refine (mul_le_mul_iff_of_pos_left_pam zero_lt_two_pam).mp ?_
    rw [two_mul_mPair]
    exact ⟨5 * x + (x + y') * (x + y') + y', by ring⟩

omit [PAModel M] in

/-! ## Section 4b: Compositional First-Order Definability (`PADefN`, `PAFunN`) -/

private def renameAllTerm (σ : ℕ → ℕ) : PATerm → PATerm
  | .var x => .var (σ x)
  | .zero => .zero
  | .succ t => .succ (renameAllTerm σ t)
  | .add t₁ t₂ => .add (renameAllTerm σ t₁) (renameAllTerm σ t₂)
  | .mul t₁ t₂ => .mul (renameAllTerm σ t₁) (renameAllTerm σ t₂)

private def renameAllFormula (σ : ℕ → ℕ) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (renameAllTerm σ t₁) (renameAllTerm σ t₂)
  | .and φ ψ => .and (renameAllFormula σ φ) (renameAllFormula σ ψ)
  | .or φ ψ => .or (renameAllFormula σ φ) (renameAllFormula σ ψ)
  | .imp φ ψ => .imp (renameAllFormula σ φ) (renameAllFormula σ ψ)
  | .all x φ => .all (σ x) (renameAllFormula σ φ)
  | .ex x φ => .ex (σ x) (renameAllFormula σ φ)

omit [PAModel M] in
private theorem evalIn_renameAllTerm (σ : ℕ → ℕ) (u : ℕ → PAM M) (t : PATerm) :
    PATerm.evalIn u (renameAllTerm σ t) = PATerm.evalIn (u ∘ σ) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

omit [PAModel M] in
private theorem holdsIn_renameAllFormula {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (u : ℕ → PAM M) (φ : PAFormula) :
    PAFormula.HoldsIn u (renameAllFormula σ φ) ↔ PAFormula.HoldsIn (u ∘ σ) φ := by
  induction φ generalizing u with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    simp only [renameAllFormula, PAFormula.HoldsIn, evalIn_renameAllTerm]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ u) (ih₂ u)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ u) (ih₂ u)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ u) (ih₂ u)
  | all x φ ih =>
    simp only [renameAllFormula, PAFormula.HoldsIn]
    refine forall_congr' fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]
  | ex x φ ih =>
    simp only [renameAllFormula, PAFormula.HoldsIn]
    refine exists_congr fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]

/-- Environment mapping `0..k-1` to `args` and `≥ k` to parameter assignment `v`. -/
def paEnv {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) (x : ℕ) : PAM M :=
  if h : x < k then args ⟨x, h⟩ else v x

omit [PAStructure M] [PAModel M] in
private theorem paEnv_lt {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : x < k) :
    paEnv v args x = args ⟨x, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

omit [PAStructure M] [PAModel M] in
private theorem paEnv_ge {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : ¬ x < k) :
    paEnv v args x = v x :=
  dite_eq_right_of_eq_false (eq_false h)

omit [PAStructure M] [PAModel M] in
theorem fin_snoc_lt {k : ℕ} {α : Type*} (args : Fin k → α) (a : α) {x : ℕ}
    (hx : x < k + 1) (hlt : x < k) :
    (Fin.snoc args a : Fin (k + 1) → α) ⟨x, hx⟩ = args ⟨x, hlt⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ α) a args ⟨x, hlt⟩

omit [PAStructure M] [PAModel M] in
theorem fin_snoc_eq {k : ℕ} {α : Type*} (args : Fin k → α) (a : α)
    (hx : k < k + 1 := Nat.lt_succ_self k) :
    (Fin.snoc args a : Fin (k + 1) → α) ⟨k, hx⟩ = a :=
  Fin.snoc_last (α := fun _ ↦ α) a args

/-- `k`-ary first-order definability with parameters in `PAM M`. -/
def PADefN (k : ℕ) (P : (Fin k → PAM M) → Prop) : Prop :=
  ∃ (φ : PAFormula) (v : ℕ → PAM M), ∀ args : Fin k → PAM M,
    PAFormula.HoldsIn (paEnv v args) φ ↔ P args

/-- `k`-ary first-order definable function on `PAM M` (via its `(k + 1)`-ary graph). -/
def PAFunN (k : ℕ) (f : (Fin k → PAM M) → PAM M) : Prop :=
  PADefN (k + 1) fun args ↦ args (Fin.last k) = f (Fin.init args)

/-- Unary first-order definability on `PAM M`. -/
abbrev PADef1 (P : PAM M → Prop) : Prop :=
  PADefN 1 fun args ↦ P (args 0)

omit [PAModel M] in
theorem paDefN_congr {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (h : ∀ args, P args ↔ Q args) (hP : PADefN k P) : PADefN k Q := by
  rcases hP with ⟨φ, v, hφ⟩
  exact ⟨φ, v, fun args ↦ (hφ args).trans (h args)⟩

omit [PAModel M] in
theorem paFunN_congr {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (h : ∀ args, f args = g args) (hf : PAFunN k f) : PAFunN k g :=
  paDefN_congr (fun args ↦ by rw [h (Fin.init args)]) hf

theorem ind1 {P : PAM M → Prop} (hP : PADef1 P) (h0 : P 0) (hs : ∀ a : PAM M, P a → P (a + 1)) :
    ∀ a : PAM M, P a := by
  rcases hP with ⟨φ, v, hφ⟩
  refine ind_pred (P := P) ⟨0, φ, v, fun a ↦ ?_⟩ h0 hs
  have heq : Function.update v 0 a = paEnv v (fun _ : Fin 1 ↦ a) := by
    funext x
    rcases x with _ | x
    · rw [Function.update_self, paEnv_lt _ _ (Nat.zero_lt_one)]
    · rw [Function.update_of_ne (Nat.succ_ne_zero x), paEnv_ge _ _ (by omega)]
  rw [heq]
  exact hφ _

theorem strong_ind1 {P : PAM M → Prop} (hP : PADef1 P)
    (hstep : ∀ a : PAM M, (∀ b < a, P b) → P a) : ∀ a : PAM M, P a := by
  rcases hP with ⟨φ, v, hφ⟩
  refine strong_ind_pred (P := P) ⟨0, φ, v, fun a ↦ ?_⟩ hstep
  have heq : Function.update v 0 a = paEnv v (fun _ : Fin 1 ↦ a) := by
    funext x
    rcases x with _ | x
    · rw [Function.update_self, paEnv_lt _ _ (Nat.zero_lt_one)]
    · rw [Function.update_of_ne (Nat.succ_ne_zero x), paEnv_ge _ _ (by omega)]
  rw [heq]
  exact hφ _

omit [PAModel M] in

omit [PAModel M] in

omit [PAModel M] in
theorem paDef_not {k : ℕ} {P : (Fin k → PAM M) → Prop} (hP : PADefN k P) :
    PADefN k (fun args ↦ ¬ P args) := by
  rcases hP with ⟨φ, v, hφ⟩
  exact ⟨φ.not, v, fun args ↦ not_congr (hφ args)⟩

omit [PAModel M] in
private theorem paDef_merge {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (hP : PADefN k P) (hQ : PADefN k Q) :
    ∃ (φ₁ φ₂ : PAFormula) (v : ℕ → PAM M), ∀ args : Fin k → PAM M,
      (PAFormula.HoldsIn (paEnv v args) φ₁ ↔ P args) ∧
      (PAFormula.HoldsIn (paEnv v args) φ₂ ↔ Q args) := by
  rcases hP with ⟨φ₁, v₁, h₁⟩
  rcases hQ with ⟨φ₂, v₂, h₂⟩
  let m := max k φ₁.maxVar
  let σ : ℕ → ℕ := fun x ↦ if x < k then x else x + m
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy with hx hy hy <;> omega
  let v : ℕ → PAM M := fun z ↦ if z < m then v₁ z else v₂ (z - m)
  refine ⟨φ₁, renameAllFormula σ φ₂, v, fun args ↦ ⟨?_, ?_⟩⟩
  · refine (holdsIn_congr (fun z hz ↦ ?_)).trans (h₁ args)
    have hlt : z < m := by
      have : z < φ₁.maxVar := by
        by_contra hge
        rw [hasFree_false_of_maxVar_le_pam (Nat.le_of_not_lt hge)] at hz
        cases hz
      exact lt_of_lt_of_le this (Nat.le_max_right _ _)
    by_cases hzk : z < k
    · rw [paEnv_lt _ _ hzk, paEnv_lt _ _ hzk]
    · rw [paEnv_ge _ _ hzk, paEnv_ge _ _ hzk]
      simp [v, hlt]
  · rw [holdsIn_renameAllFormula hσ_inj]
    refine (holdsIn_congr (fun z _ ↦ ?_)).trans (h₂ args)
    by_cases hzk : z < k
    · change paEnv v args (if z < k then z else z + m) = paEnv v₂ args z
      simp only [hzk, ↓reduceIte]
      rw [paEnv_lt _ _ hzk, paEnv_lt _ _ hzk]
    · change paEnv v args (if z < k then z else z + m) = paEnv v₂ args z
      have hge : ¬ (z + m < k) := by omega
      have hge_m : ¬ (z + m < m) := by omega
      simp only [hzk, ↓reduceIte]
      rw [paEnv_ge _ _ hge, paEnv_ge _ _ hzk]
      simp [v, hge_m]

omit [PAModel M] in
theorem paDef_and {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (hP : PADefN k P) (hQ : PADefN k Q) : PADefN k (fun args ↦ P args ∧ Q args) := by
  obtain ⟨φ₁, φ₂, v, h⟩ := paDef_merge hP hQ
  exact ⟨.and φ₁ φ₂, v, fun args ↦ and_congr (h args).1 (h args).2⟩

omit [PAModel M] in
theorem paDef_or {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (hP : PADefN k P) (hQ : PADefN k Q) : PADefN k (fun args ↦ P args ∨ Q args) := by
  obtain ⟨φ₁, φ₂, v, h⟩ := paDef_merge hP hQ
  exact ⟨.or φ₁ φ₂, v, fun args ↦ or_congr (h args).1 (h args).2⟩

omit [PAModel M] in
theorem paDef_imp {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (hP : PADefN k P) (hQ : PADefN k Q) : PADefN k (fun args ↦ P args → Q args) := by
  obtain ⟨φ₁, φ₂, v, h⟩ := paDef_merge hP hQ
  exact ⟨.imp φ₁ φ₂, v, fun args ↦ imp_congr (h args).1 (h args).2⟩

omit [PAModel M] in

omit [PAStructure M] [PAModel M] in
private theorem update_paEnv_eq_snoc {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) (a : PAM M) :
    Function.update (paEnv v args) k a = paEnv v (Fin.snoc args a) := by
  funext x
  by_cases hxk : x = k
  · subst hxk
    rw [Function.update_self, paEnv_lt _ _ (Nat.lt_succ_self x), fin_snoc_eq]
  · rw [Function.update_of_ne hxk]
    by_cases hlt : x < k
    · have hlt' : x < k + 1 := Nat.lt_succ_of_lt hlt
      rw [paEnv_lt _ _ hlt, paEnv_lt _ _ hlt', fin_snoc_lt _ _ hlt' hlt]
    · have hlt' : ¬ (x < k + 1) := by omega
      rw [paEnv_ge _ _ hlt, paEnv_ge _ _ hlt']

omit [PAModel M] in
theorem paDef_ex {k : ℕ} {P : (Fin (k + 1) → PAM M) → Prop} (hP : PADefN (k + 1) P) :
    PADefN k (fun args ↦ ∃ a : PAM M, P (Fin.snoc args a)) := by
  rcases hP with ⟨φ, v, hφ⟩
  refine ⟨.ex k φ, v, fun args ↦ ?_⟩
  simp only [PAFormula.HoldsIn]
  exact exists_congr fun a ↦ by rw [update_paEnv_eq_snoc]; exact hφ (Fin.snoc args a)

omit [PAModel M] in
theorem paDef_all {k : ℕ} {P : (Fin (k + 1) → PAM M) → Prop} (hP : PADefN (k + 1) P) :
    PADefN k (fun args ↦ ∀ a : PAM M, P (Fin.snoc args a)) := by
  rcases hP with ⟨φ, v, hφ⟩
  refine ⟨.all k φ, v, fun args ↦ ?_⟩
  simp only [PAFormula.HoldsIn]
  exact forall_congr' fun a ↦ by rw [update_paEnv_eq_snoc]; exact hφ (Fin.snoc args a)

omit [PAModel M] in
theorem paDef_weaken {k : ℕ} {P : (Fin k → PAM M) → Prop} (hP : PADefN k P) :
    PADefN (k + 1) (fun args ↦ P (Fin.init args)) := by
  rcases hP with ⟨φ, v, hφ⟩
  let σ : ℕ → ℕ := fun x ↦ if x < k then x else x + 1
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy with hx hy hy <;> omega
  let v' : ℕ → PAM M := fun z ↦ v (z - 1)
  refine ⟨renameAllFormula σ φ, v', fun args ↦ ?_⟩
  rw [holdsIn_renameAllFormula hσ_inj]
  refine (holdsIn_congr (fun z _ ↦ ?_)).trans (hφ (Fin.init args))
  by_cases hzk : z < k
  · have hzk1 : z < k + 1 := Nat.lt_succ_of_lt hzk
    change paEnv v' args (if z < k then z else z + 1) = paEnv v (Fin.init args) z
    simp only [hzk, ↓reduceIte]
    rw [paEnv_lt _ _ hzk1, paEnv_lt _ _ hzk]
    rfl
  · have hge : ¬ (z + 1 < k + 1) := by omega
    change paEnv v' args (if z < k then z else z + 1) = paEnv v (Fin.init args) z
    simp only [hzk, ↓reduceIte]
    rw [paEnv_ge _ _ hge, paEnv_ge _ _ hzk]
    rfl

omit [PAModel M] in
private theorem paDef_subst_last {k : ℕ} {f : (Fin k → PAM M) → PAM M}
    {R : (Fin (k + 1) → PAM M) → Prop} (hf : PAFunN k f) (hR : PADefN (k + 1) R) :
    PADefN k (fun args ↦ R (Fin.snoc args (f args))) := by
  refine paDefN_congr (fun args ↦ ?_) (paDef_ex (paDef_and hf hR))
  constructor
  · rintro ⟨a, ha, hr⟩
    rw [Fin.snoc_last, Fin.init_snoc] at ha
    rwa [← ha]
  · intro hr
    exact ⟨f args, by rw [Fin.snoc_last, Fin.init_snoc], hr⟩

omit [PAModel M] in
theorem paFun_weaken {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN (k + 1) (fun args ↦ f (Fin.init args)) := by
  rcases hf with ⟨φ, v, hφ⟩
  let σ : ℕ → ℕ := fun x ↦ if x < k then x else x + 1
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy with hx hy hy <;> omega
  let v' : ℕ → PAM M := fun z ↦ v (z - 1)
  refine ⟨renameAllFormula σ φ, v', fun args ↦ ?_⟩
  rw [holdsIn_renameAllFormula hσ_inj]
  let args₀ : Fin (k + 1) → PAM M :=
    Fin.snoc (Fin.init (Fin.init args)) (args (Fin.last (k + 1)))
  have htran : PAFormula.HoldsIn (paEnv v' args ∘ σ) φ ↔ PAFormula.HoldsIn (paEnv v args₀) φ := by
    refine holdsIn_congr fun z _ ↦ ?_
    by_cases hzk : z < k
    · have hzk1 : z < k + 1 := Nat.lt_succ_of_lt hzk
      have hzk2 : z < k + 2 := Nat.lt_succ_of_lt hzk1
      change paEnv v' args (if z < k then z else z + 1) = paEnv v args₀ z
      simp only [hzk, ↓reduceIte]
      rw [paEnv_lt _ _ hzk2, paEnv_lt _ _ hzk1]
      dsimp only [args₀]
      rw [fin_snoc_lt _ _ hzk1 hzk]
      rfl
    · by_cases heq : z = k
      · subst heq
        change paEnv v' args (if z < z then z else z + 1) = paEnv v args₀ z
        simp only [Nat.lt_irrefl, ↓reduceIte]
        rw [paEnv_lt _ _ (Nat.lt_succ_self (z + 1)), paEnv_lt _ _ (Nat.lt_succ_self z)]
        dsimp only [args₀]
        rw [fin_snoc_eq]
        rfl
      · have hge2 : ¬ (z + 1 < k + 2) := by omega
        have hge1 : ¬ (z < k + 1) := by omega
        change paEnv v' args (if z < k then z else z + 1) = paEnv v args₀ z
        simp only [hzk, ↓reduceIte]
        rw [paEnv_ge _ _ hge2, paEnv_ge _ _ hge1]
        rfl
  rw [htran, hφ args₀]
  dsimp only [args₀]
  rw [Fin.snoc_last, Fin.init_snoc]

omit [PAModel M] in
theorem paFun_proj {k : ℕ} (i : Fin k) : PAFunN k (fun args : Fin k → PAM M ↦ args i) := by
  refine ⟨.eq (.var k) (.var i.val), fun _ ↦ 0, fun args ↦ ?_⟩
  simp only [PAFormula.HoldsIn, evalIn_var]
  rw [paEnv_lt _ _ (Nat.lt_succ_self k), paEnv_lt _ _ (Nat.lt_succ_of_lt i.isLt)]
  rfl

omit [PAModel M] in
theorem paFun_const {k : ℕ} (c : PAM M) : PAFunN k (fun _ : Fin k → PAM M ↦ c) := by
  refine ⟨.eq (.var k) (.var (k + 1)), fun _ ↦ c, fun args ↦ ?_⟩
  simp only [PAFormula.HoldsIn, evalIn_var]
  rw [paEnv_lt _ _ (Nat.lt_succ_self k), paEnv_ge _ _ (Nat.lt_irrefl (k + 1))]
  rfl

omit [PAModel M] in
theorem paDef_eq {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun args ↦ f args = g args) := by
  refine paDefN_congr (fun args ↦ ?_) (paDef_ex (paDef_and hf hg))
  exact ⟨fun ⟨a, ha, hb⟩ ↦ by
    rw [Fin.snoc_last, Fin.init_snoc] at ha hb
    exact ha.symm.trans hb,
    fun h ↦ ⟨f args, by rw [Fin.snoc_last, Fin.init_snoc],
      by rw [Fin.snoc_last, Fin.init_snoc, h]⟩⟩

omit [PAModel M] in
theorem paDef_le {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun args ↦ f args ≤ g args) := by
  have hbase : PADefN (k + 2) (fun args : Fin (k + 2) → PAM M ↦
      args ⟨k, by omega⟩ ≤ args (Fin.last (k + 1))) := by
    refine ⟨paLe (.var k) (.var (k + 1)), fun _ ↦ 0, fun args ↦ ?_⟩
    rw [paLe_holdsIn_iff, evalIn_var, evalIn_var,
      paEnv_lt _ _ (by omega : k < k + 2), paEnv_lt _ _ (Nat.lt_succ_self (k + 1))]
    rfl
  have h1 := paDef_subst_last (paFun_weaken hg) hbase
  have h2 := paDef_subst_last hf h1
  refine paDefN_congr (fun args ↦ ?_) h2
  rw [Fin.snoc_last, Fin.init_snoc, fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k), fin_snoc_eq]

theorem paDef_lt {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun args ↦ f args < g args) :=
  paDefN_congr (fun _ ↦ lt_iff_le_and_ne.symm)
    (paDef_and (paDef_le hf hg) (paDef_not (paDef_eq hf hg)))

omit [PAModel M] in
theorem paFun_add {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args + g args) := by
  have hbase : PADefN (k + 3) (fun args : Fin (k + 3) → PAM M ↦
      args ⟨k, by omega⟩ = args ⟨k + 1, by omega⟩ + args (Fin.last (k + 2))) := by
    refine ⟨.eq (.var k) (.add (.var (k + 1)) (.var (k + 2))), fun _ ↦ 0, fun args ↦ ?_⟩
    simp only [PAFormula.HoldsIn, evalIn_add, evalIn_var]
    rw [paEnv_lt _ _ (by omega : k < k + 3), paEnv_lt _ _ (by omega : k + 1 < k + 3),
      paEnv_lt _ _ (Nat.lt_succ_self (k + 2))]
    rfl
  have h1 := paDef_subst_last (paFun_weaken (paFun_weaken hg)) hbase
  have h2 := paDef_subst_last (paFun_weaken hf) h1
  refine paDefN_congr (fun args ↦ ?_) h2
  simp only [Fin.snoc_last, Fin.init_snoc]
  rw [fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k),
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_eq]
  rfl

omit [PAModel M] in
theorem paFun_mul {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args * g args) := by
  have hbase : PADefN (k + 3) (fun args : Fin (k + 3) → PAM M ↦
      args ⟨k, by omega⟩ = args ⟨k + 1, by omega⟩ * args (Fin.last (k + 2))) := by
    refine ⟨.eq (.var k) (.mul (.var (k + 1)) (.var (k + 2))), fun _ ↦ 0, fun args ↦ ?_⟩
    simp only [PAFormula.HoldsIn, evalIn_mul, evalIn_var]
    rw [paEnv_lt _ _ (by omega : k < k + 3), paEnv_lt _ _ (by omega : k + 1 < k + 3),
      paEnv_lt _ _ (Nat.lt_succ_self (k + 2))]
    rfl
  have h1 := paDef_subst_last (paFun_weaken (paFun_weaken hg)) hbase
  have h2 := paDef_subst_last (paFun_weaken hf) h1
  refine paDefN_congr (fun args ↦ ?_) h2
  simp only [Fin.snoc_last, Fin.init_snoc]
  rw [fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k),
    fin_snoc_lt _ _ (by omega) (by omega),
    fin_snoc_eq]
  rfl

theorem paFun_sub {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args - g args) := by
  let z : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ a (Fin.last k)
  let f' : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ f (Fin.init a)
  let g' : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ g (Fin.init a)
  have hz : PAFunN (k + 1) z := paFun_proj (Fin.last k)
  have hf' : PAFunN (k + 1) f' := paFun_weaken hf
  have hg' : PAFunN (k + 1) g' := paFun_weaken hg
  refine paDefN_congr (fun a ↦ ?_)
    (paDef_or
      (paDef_and (paDef_le hg' hf') (paDef_eq (paFun_add hg' hz) hf'))
      (paDef_and (paDef_lt hf' hg') (paDef_eq hz (paFun_const 0))))
  dsimp only [z, f', g']
  by_cases hle : g (Fin.init a) ≤ f (Fin.init a)
  · have hnotlt : ¬ f (Fin.init a) < g (Fin.init a) := not_lt_of_ge hle
    simp only [hle, true_and, hnotlt, false_and, or_false]
    rw [eq_comm (a := a (Fin.last k)), sub_eq_iff_eq_add_pam hle, eq_comm]
  · have hlt : f (Fin.init a) < g (Fin.init a) := lt_of_not_ge hle
    have hsub0 : f (Fin.init a) - g (Fin.init a) = 0 := sub_eq_zero_of_le_pam (le_of_lt hlt)
    simp [hle, hlt, hsub0]

theorem paFun_div {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args / g args) := by
  let q : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ a (Fin.last k)
  let f' : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ f (Fin.init a)
  let g' : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ g (Fin.init a)
  have hq : PAFunN (k + 1) q := paFun_proj (Fin.last k)
  have hf' : PAFunN (k + 1) f' := paFun_weaken hf
  have hg' : PAFunN (k + 1) g' := paFun_weaken hg
  have hrem : PADefN (k + 2) (fun b : Fin (k + 2) → PAM M ↦
      f' (Fin.init b) = g' (Fin.init b) * q (Fin.init b) + b (Fin.last (k + 1)) ∧
        b (Fin.last (k + 1)) < g' (Fin.init b)) := by
    have hr : PAFunN (k + 2) (fun b : Fin (k + 2) → PAM M ↦ b (Fin.last (k + 1))) :=
      paFun_proj (Fin.last (k + 1))
    exact paDef_and
      (paDef_eq (paFun_weaken hf') (paFun_add (paFun_mul (paFun_weaken hg') (paFun_weaken hq)) hr))
      (paDef_lt hr (paFun_weaken hg'))
  refine paDefN_congr (fun a ↦ ?_)
    (paDef_or
      (paDef_and (paDef_eq hg' (paFun_const 0)) (paDef_eq hq (paFun_const 0)))
      (paDef_and (paDef_lt (paFun_const 0) hg') (paDef_ex hrem)))
  dsimp only [q, f', g']
  by_cases hg0 : g (Fin.init a) = 0
  · have hdiv0 : f (Fin.init a) / 0 = 0 := dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))
    simp [hg0, hdiv0]
  · have hpos : 0 < g (Fin.init a) := pos_iff_ne_zero_pam.mpr hg0
    simp only [hg0, false_and, hpos, true_and, false_or]
    constructor
    · rintro ⟨r, heq, hrlt⟩
      simp only [Fin.init_snoc, Fin.snoc_last] at heq hrlt
      exact ((div_mod_eq_iff hrlt).mpr heq).1.symm
    · intro hqeq
      refine ⟨f (Fin.init a) % g (Fin.init a), ?_⟩
      simp only [Fin.init_snoc, Fin.snoc_last, hqeq]
      exact ⟨(div_add_mod_pam _ _).symm, mod_lt_pam _ hpos⟩

theorem paFun_mod {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args % g args) := by
  refine paFunN_congr (fun args ↦ ?_) (paFun_sub hf (paFun_mul hg (paFun_div hf hg)))
  exact (sub_eq_iff_eq_add_pam ⟨f args % g args, div_add_mod_pam _ _⟩).mpr
    (div_add_mod_pam _ _).symm

theorem paFun_mPair {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ mPair (f args) (g args)) := by
  unfold mPair
  exact paFun_add hf
    (paFun_div (paFun_mul (paFun_add hf hg) (paFun_add (paFun_add hf hg) (paFun_const 1)))
      (paFun_const 2))

theorem paFun_mUnpair_fst {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun args ↦ (mUnpair (f args)).1) := by
  have hpair : PADefN (k + 2) (fun b : Fin (k + 2) → PAM M ↦
      mPair (b ⟨k, by omega⟩) (b (Fin.last (k + 1))) = f (Fin.init (Fin.init b))) :=
    paDef_eq (paFun_mPair (paFun_proj ⟨k, by omega⟩) (paFun_proj (Fin.last (k + 1))))
      (paFun_weaken (paFun_weaken hf))
  refine paDefN_congr (fun a ↦ ?_) (paDef_ex hpair)
  constructor
  · rintro ⟨y, hy⟩
    rw [Fin.snoc_last, Fin.init_snoc, fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k)] at hy
    change mPair (a (Fin.last k)) y = f (Fin.init a) at hy
    dsimp only
    rw [← hy, mUnpair_mPair]
  · intro hx
    refine ⟨(mUnpair (f (Fin.init a))).2, ?_⟩
    rw [Fin.snoc_last, Fin.init_snoc, fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k)]
    change mPair (a (Fin.last k)) (mUnpair (f (Fin.init a))).2 = f (Fin.init a)
    rw [hx, mPair_mUnpair]

theorem paFun_mUnpair_snd {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun args ↦ (mUnpair (f args)).2) := by
  have hpair : PADefN (k + 2) (fun b : Fin (k + 2) → PAM M ↦
      mPair (b (Fin.last (k + 1))) (b ⟨k, by omega⟩) = f (Fin.init (Fin.init b))) :=
    paDef_eq (paFun_mPair (paFun_proj (Fin.last (k + 1))) (paFun_proj ⟨k, by omega⟩))
      (paFun_weaken (paFun_weaken hf))
  refine paDefN_congr (fun a ↦ ?_) (paDef_ex hpair)
  constructor
  · rintro ⟨x, hx⟩
    rw [Fin.snoc_last, Fin.init_snoc, fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k)] at hx
    change mPair x (a (Fin.last k)) = f (Fin.init a) at hx
    dsimp only
    rw [← hx, mUnpair_mPair]
  · intro hy
    refine ⟨(mUnpair (f (Fin.init a))).1, ?_⟩
    rw [Fin.snoc_last, Fin.init_snoc, fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k)]
    change mPair (mUnpair (f (Fin.init a))).1 (a (Fin.last k)) = f (Fin.init a)
    rw [hy, mPair_mUnpair]

omit [PAModel M] in

omit [PAModel M] in

/-! ## Section 5: Gödel's $\beta$-Function, `mBeta_snoc`, and `mBeta_concat` -/

/-- Gödel's $\beta$-function $c \bmod (1 + (i + 1) d)$ on `PAM M`. -/
noncomputable def mBeta (c d i : PAM M) : PAM M :=
  c % (1 + (i + 1) * d)

theorem paFun_mBeta {k : ℕ} {fc fd fi : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hd : PAFunN k fd) (hi : PAFunN k fi) :
    PAFunN k (fun args ↦ mBeta (fc args) (fd args) (fi args)) :=
  paFun_mod hc (paFun_add (paFun_const 1) (paFun_mul (paFun_add hi (paFun_const 1)) hd))

private def DvdPAM (a b : PAM M) : Prop := ∃ q : PAM M, b = a * q

private def BezoutPAM (a b : PAM M) : Prop := ∃ u v : PAM M, u * a = v * b + 1

omit [PAModel M] in
private theorem paDef_dvd {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun args ↦ DvdPAM (f args) (g args)) := by
  refine paDefN_congr (fun args ↦ ?_)
    (paDef_ex (paDef_eq (paFun_weaken hg)
      (paFun_mul (paFun_weaken hf) (paFun_proj (Fin.last k)))))
  simp only [DvdPAM, Fin.snoc_last, Fin.init_snoc]

omit [PAModel M] in
private theorem paDef_bezout {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun args ↦ BezoutPAM (f args) (g args)) := by
  have hu : PAFunN (k + 2) (fun b : Fin (k + 2) → PAM M ↦ b ⟨k, by omega⟩) :=
    paFun_proj ⟨k, by omega⟩
  have hv : PAFunN (k + 2) (fun b : Fin (k + 2) → PAM M ↦ b (Fin.last (k + 1))) :=
    paFun_proj (Fin.last (k + 1))
  have hf2 : PAFunN (k + 2) (fun b : Fin (k + 2) → PAM M ↦ f (Fin.init (Fin.init b))) :=
    paFun_weaken (paFun_weaken hf)
  have hg2 : PAFunN (k + 2) (fun b : Fin (k + 2) → PAM M ↦ g (Fin.init (Fin.init b))) :=
    paFun_weaken (paFun_weaken hg)
  refine paDefN_congr (fun args ↦ ?_)
    (paDef_ex (paDef_ex
      (paDef_eq (paFun_mul hu hf2) (paFun_add (paFun_mul hv hg2) (paFun_const 1)))))
  refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
  rw [Fin.snoc_last, Fin.init_snoc, Fin.init_snoc,
    fin_snoc_lt _ _ (by omega) (Nat.lt_succ_self k), fin_snoc_eq]

private theorem bezout_one_left (b : PAM M) : BezoutPAM 1 b :=
  ⟨1, 0, by ring⟩

private theorem bezout_mul_left {a₁ a₂ b : PAM M} (h₁ : BezoutPAM a₁ b)
    (h₂ : BezoutPAM a₂ b) : BezoutPAM (a₁ * a₂) b := by
  rcases h₁ with ⟨u₁, v₁, e₁⟩
  rcases h₂ with ⟨u₂, v₂, e₂⟩
  refine ⟨u₁ * u₂, v₁ * v₂ * b + v₁ + v₂, ?_⟩
  calc (u₁ * u₂) * (a₁ * a₂)
    _ = (u₁ * a₁) * (u₂ * a₂) := by ring
    _ = (v₁ * b + 1) * (v₂ * b + 1) := by rw [e₁, e₂]
    _ = (v₁ * v₂ * b + v₁ + v₂) * b + 1 := by ring

private theorem bezout_beta_moduli {d i k : PAM M} (hd : 0 < d) (hik : i < k)
    (hdvd : DvdPAM (k - i) d) :
    BezoutPAM (1 + (i + 1) * d) (1 + (k + 1) * d) := by
  rcases hdvd with ⟨q, hq⟩
  have hki_le : i ≤ k := le_of_lt hik
  have hq_pos : 0 < q := by
    rcases eq_zero_or_exists_succ q with rfl | ⟨q', rfl⟩
    · rw [mul_zero] at hq
      exact absurd hq (ne_of_gt hd)
    · exact ⟨q', by ring⟩
  set a := i + 1
  set b := k + 1
  set δ := k - i
  set si := 1 + a * d
  set sk := 1 + b * d
  have hb_eq : b = a + δ := by
    dsimp only [a, b, δ]
    calc k + 1
      _ = (i + (k - i)) + 1 := congrArg (· + 1) (add_sub_of_le_pam hki_le).symm
      _ = (i + 1) + (k - i) := by ring
  have habq_pos : 1 ≤ a * b * q := by
    rcases eq_zero_or_exists_succ q with rfl | ⟨q', rfl⟩
    · exact absurd rfl (ne_of_gt hq_pos)
    · exact ⟨i * (k + 1) * (q' + 1) + k * (q' + 1) + q', by dsimp only [a, b]; ring⟩
  set U := a * a * q
  set V := a * b * q - 1
  have hV : V + 1 = a * b * q := sub_add_cancel_pam habq_pos
  have hUV : V * si + 1 = U * sk := by
    apply (add_right_inj_pam si).mp
    calc (V * si + 1) + si
      _ = (V + 1) * si + 1 := by ring
      _ = a * (a + δ) * q * (1 + a * (δ * q)) + 1 := by rw [hV, hb_eq, ← hq]
      _ = a * a * q * (1 + (a + δ) * (δ * q)) + (1 + a * (δ * q)) := by ring
      _ = U * sk + si := by dsimp only [U, si, sk]; rw [hb_eq, ← hq]
  have hu_le : V ≤ (V + 1) * sk :=
    ⟨(V + 1) * b * d + 1, by dsimp only [sk]; ring⟩
  set u := (V + 1) * sk - V
  have hu : u + V = (V + 1) * sk := sub_add_cancel_pam hu_le
  have hv_le : U ≤ (V + 1) * si := by
    have hU_le : U ≤ U * sk := ⟨U * (b * d), by dsimp only [sk]; ring⟩
    refine le_trans hU_le ?_
    rw [← hUV]
    exact ⟨a * d, by dsimp only [si]; ring⟩
  set v := (V + 1) * si - U
  have hv : v + U = (V + 1) * si := sub_add_cancel_pam hv_le
  refine ⟨u, v, ?_⟩
  apply (add_right_inj_pam (U * sk)).mp
  calc u * si + U * sk
    _ = u * si + (V * si + 1) := by rw [← hUV]
    _ = (u + V) * si + 1 := by ring
    _ = (V + 1) * si * sk + 1 := by rw [hu]; ring
    _ = (v + U) * sk + 1 := by rw [← hv]
    _ = (v * sk + 1) + U * sk := by ring

private theorem exists_common_multiple (B : PAM M) :
    ∃ D : PAM M, 0 < D ∧ ∀ k : PAM M, 0 < k → k ≤ B → DvdPAM k D := by
  have hdef : PADef1 (fun b : PAM M ↦
      ∃ D : PAM M, 0 < D ∧ ∀ k : PAM M, 0 < k → k ≤ b → DvdPAM k D) := by
    have hb2 : PAFunN 3 (fun a : Fin 3 → PAM M ↦ a 0) := paFun_proj 0
    have hD2 : PAFunN 3 (fun a : Fin 3 → PAM M ↦ a 1) := paFun_proj 1
    have hk2 : PAFunN 3 (fun a : Fin 3 → PAM M ↦ a 2) := paFun_proj 2
    have hbody : PADefN 2 (fun a : Fin 2 → PAM M ↦ 0 < a 1 ∧
        ∀ k : PAM M, 0 < k → k ≤ a 0 → DvdPAM k (a 1)) := by
      refine paDefN_congr (fun a ↦ ?_)
        (paDef_and (paDef_lt (paFun_const 0) (paFun_proj 1))
          (paDef_all (paDef_imp (paDef_lt (paFun_const 0) hk2)
            (paDef_imp (paDef_le hk2 hb2) (paDef_dvd hk2 hD2)))))
      simp [Fin.snoc]
    refine paDefN_congr (fun a ↦ ?_) (paDef_ex hbody)
    simp [Fin.snoc]
  refine ind1 hdef ?_ ?_ B
  · refine ⟨1, zero_lt_one_pam, fun k hk hle ↦ ?_⟩
    rw [le_zero_iff_pam.mp hle] at hk
    exact absurd hk (lt_irrefl 0)
  · rintro b ⟨D, hD_pos, hD⟩
    refine ⟨D * (b + 1), ?_, fun k hk hle ↦ ?_⟩
    · rcases hD_pos with ⟨d', hd'⟩
      exact ⟨d' * (b + 1) + b, by rw [← hd']; ring⟩
    · rcases le_add_one_iff.mp hle with hkb | rfl
      · rcases hD k hk hkb with ⟨q, hq⟩
        exact ⟨q * (b + 1), by rw [hq]; ring⟩
      · exact ⟨D, mul_comm D (b + 1)⟩

/-- Extend a $\beta$-coded sequence `(c, d)` of length `n` in `PAM M` by appending `val` at index
`n`. -/
theorem mBeta_snoc (n c d val : PAM M) :
    ∃ c' d' : PAM M, (∀ i < n, mBeta c' d' i = mBeta c d i) ∧ mBeta c' d' n = val := by
  obtain ⟨D₀, hD₀_pos, hD₀_dvd⟩ := exists_common_multiple (n + 1)
  let d' := D₀ * (c + val + 1)
  have hd'_pos : 0 < d' := by
    rcases hD₀_pos with ⟨m, hm⟩
    exact ⟨m * (c + val + 1) + c + val, by dsimp only [d']; rw [← hm]; ring⟩
  have hd'_dvd : ∀ k : PAM M, 0 < k → k ≤ n + 1 → DvdPAM k d' := by
    intro k hk hle
    rcases hD₀_dvd k hk hle with ⟨q, hq⟩
    exact ⟨q * (c + val + 1), by dsimp only [d']; rw [hq]; ring⟩
  have hd'_gt_c : c < d' := by
    rcases eq_zero_or_exists_succ D₀ with rfl | ⟨m, rfl⟩
    · exact absurd rfl (ne_of_gt hD₀_pos)
    · exact ⟨val + m * (c + val + 1), by dsimp only [d']; ring⟩
  have hd'_gt_val : val < d' := by
    rcases eq_zero_or_exists_succ D₀ with rfl | ⟨m, rfl⟩
    · exact absurd rfl (ne_of_gt hD₀_pos)
    · exact ⟨c + m * (c + val + 1), by dsimp only [d']; ring⟩
  let s : PAM M → PAM M := fun i ↦ 1 + (i + 1) * d'
  have hs_pos : ∀ i : PAM M, 0 < s i := fun i ↦ ⟨(i + 1) * d', by dsimp only [s]; ring⟩
  have hbez_step : ∀ k : PAM M, k ≤ n →
      ∃ Mk : PAM M, 0 < Mk ∧ (∀ i < k, DvdPAM (s i) Mk) ∧ BezoutPAM Mk (s k) := by
    intro k hkn
    have hdef_bez : PADef1 (fun j : PAM M ↦ j ≤ k →
        ∃ Mj : PAM M, 0 < Mj ∧ (∀ i < j, DvdPAM (s i) Mj) ∧ BezoutPAM Mj (s k)) := by
      have hs_fun : PAFunN 3 (fun a : Fin 3 → PAM M ↦ s (a 2)) :=
        paFun_add (paFun_const 1)
          (paFun_mul (paFun_add (paFun_proj 2) (paFun_const 1)) (paFun_const d'))
      have hinner : PADefN 2 (fun a : Fin 2 → PAM M ↦ 0 < a 1 ∧
          (∀ i < a 0, DvdPAM (s i) (a 1)) ∧ BezoutPAM (a 1) (s k)) := by
        have hforall : PADefN 2 (fun a : Fin 2 → PAM M ↦
            ∀ i : PAM M, i < a 0 → DvdPAM (s i) (a 1)) := by
          refine paDefN_congr (fun a ↦ ?_)
            (paDef_all (paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 0))
              (paDef_dvd hs_fun (paFun_proj 1))))
          simp [Fin.snoc]
        exact paDef_and (paDef_lt (paFun_const 0) (paFun_proj 1))
          (paDef_and hforall (paDef_bezout (paFun_proj 1) (paFun_const (s k))))
      refine paDefN_congr (fun a ↦ ?_)
        (paDef_imp (paDef_le (paFun_proj 0) (paFun_const k)) (paDef_ex hinner))
      simp [Fin.snoc]
    refine ind1 hdef_bez ?_ ?_ k le_rfl
    · intro _
      exact ⟨1, zero_lt_one_pam, fun _ hi ↦ absurd hi (not_lt_zero_pam _), bezout_one_left (s k)⟩
    · intro j ih hjk
      have hj_lt_k : j < k := hjk
      obtain ⟨Mj, hMj_pos, hMj_dvd, hMj_bez⟩ := ih (le_of_lt hj_lt_k)
      have hkj_pos : 0 < k - j := by
        have ⟨m, hm⟩ := hj_lt_k
        have hsub : k - j = 1 + m :=
          (sub_eq_iff_eq_add_pam (le_of_lt hj_lt_k)).mpr (by rw [← hm]; ring)
        rw [hsub]
        exact ⟨m, by ring⟩
      have hkj_le : k - j ≤ n + 1 := by
        refine le_trans (b := k) ?_ (le_trans hkn ⟨1, rfl⟩)
        exact ⟨j, sub_add_cancel_pam (le_of_lt hj_lt_k)⟩
      have hbez_jk : BezoutPAM (s j) (s k) :=
        bezout_beta_moduli hd'_pos hj_lt_k (hd'_dvd (k - j) hkj_pos hkj_le)
      refine ⟨Mj * s j, ?_, ?_, bezout_mul_left hMj_bez hbez_jk⟩
      · rcases hMj_pos with ⟨m₁, hm₁⟩
        rcases hs_pos j with ⟨m₂, hm₂⟩
        exact ⟨m₁ * (1 + m₂) + m₂, by rw [← hm₁, ← hm₂]; ring⟩
      · intro i hi
        rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hi) with hilt | rfl
        · rcases hMj_dvd i hilt with ⟨q, hq⟩
          exact ⟨q * s j, by rw [hq]; ring⟩
        · exact ⟨Mj, mul_comm Mj (s i)⟩
  let target : PAM M → PAM M := fun i ↦ if i < n then mBeta c d i else val
  have htarget_lt : ∀ i : PAM M, target i < s i := by
    intro i
    dsimp only [target, s]
    split_ifs with hin
    · have hle_c : mBeta c d i ≤ c := by
        unfold mBeta
        have hdiv := div_add_mod_pam c (1 + (i + 1) * d)
        exact ⟨(1 + (i + 1) * d) * (c / (1 + (i + 1) * d)), by rw [add_comm]; exact hdiv⟩
      exact lt_of_le_of_lt hle_c (lt_of_lt_of_le hd'_gt_c ⟨1 + i * d', by ring⟩)
    · exact lt_of_lt_of_le hd'_gt_val ⟨1 + i * d', by ring⟩
  have hdef_crt : PADef1 (fun k : PAM M ↦ k ≤ n + 1 →
      ∃ x : PAM M, ∀ i < k, x % s i = target i) := by
    have hsi : PAFunN 3 (fun a : Fin 3 → PAM M ↦ s (a 2)) :=
      paFun_add (paFun_const 1)
        (paFun_mul (paFun_add (paFun_proj 2) (paFun_const 1)) (paFun_const d'))
    have htar : PADefN 3 (fun a : Fin 3 → PAM M ↦ a 1 % s (a 2) = target (a 2)) := by
      have hmod_x : PAFunN 3 (fun a : Fin 3 → PAM M ↦ a 1 % s (a 2)) :=
        paFun_mod (paFun_proj 1) hsi
      have hbeta_cd : PAFunN 3 (fun a : Fin 3 → PAM M ↦ mBeta c d (a 2)) :=
        paFun_mBeta (paFun_const c) (paFun_const d) (paFun_proj 2)
      refine paDefN_congr (fun a ↦ ?_)
        (paDef_and
          (paDef_imp (paDef_lt (paFun_proj 2) (paFun_const n)) (paDef_eq hmod_x hbeta_cd))
          (paDef_imp (paDef_not (paDef_lt (paFun_proj 2) (paFun_const n)))
            (paDef_eq hmod_x (paFun_const val))))
      dsimp only [target]
      split_ifs with hlt <;> simp [hlt]
    have hex_x : PADefN 1 (fun a : Fin 1 → PAM M ↦
        ∃ x : PAM M, ∀ i < a 0, x % s i = target i) := by
      have hfor_i : PADefN 2 (fun a : Fin 2 → PAM M ↦
          ∀ i : PAM M, i < a 0 → a 1 % s i = target i) := by
        refine paDefN_congr (fun a ↦ ?_)
          (paDef_all (paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 0)) htar))
        simp [Fin.snoc]
      refine paDefN_congr (fun a ↦ ?_) (paDef_ex hfor_i)
      simp [Fin.snoc]
    exact paDef_imp (paDef_le (paFun_proj 0) (paFun_const (n + 1))) hex_x
  have hcrt := ind1 hdef_crt
    (fun _ ↦ ⟨0, fun _ hi ↦ absurd hi (not_lt_zero_pam _)⟩)
    (fun k ih hk1 ↦ ?_) (n + 1) le_rfl
  · obtain ⟨c', hc'⟩ := hcrt
    refine ⟨c', d', fun i hi ↦ ?_, ?_⟩
    · have h := hc' i (lt_trans hi (lt_succ_self_pam n))
      simpa [mBeta, s, target, hi] using h
    · have h := hc' n (lt_succ_self_pam n)
      simpa [mBeta, s, target, lt_irrefl n] using h
  · have hkn : k ≤ n := by
      rcases hk1 with ⟨m, hm⟩
      exact ⟨m, (add_right_inj_pam 1).mp (by rw [← hm]; ring)⟩
    obtain ⟨xk, hxk⟩ := ih (le_trans ⟨1, rfl⟩ hk1)
    obtain ⟨Mk, _, hMk_dvd, ⟨u, v, huv⟩⟩ := hbez_step k hkn
    let rem := xk % s k
    have hrem_le : rem ≤ s k := le_of_lt (mod_lt_pam xk (hs_pos k))
    let δmod := (s k - rem) + target k
    have hxδ : xk + δmod = s k * (xk / s k + 1) + target k := by
      calc xk + δmod
        _ = (s k * (xk / s k) + rem) + ((s k - rem) + target k) := by
            conv_lhs => rw [← div_add_mod_pam xk (s k)]
        _ = s k * (xk / s k) + (rem + (s k - rem)) + target k := by ring
        _ = s k * (xk / s k) + s k + target k := by rw [add_sub_of_le_pam hrem_le]
        _ = s k * (xk / s k + 1) + target k := by ring
    let x' := xk + Mk * (u * δmod)
    refine ⟨x', fun i hi ↦ ?_⟩
    rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hi) with hilt | rfl
    · obtain ⟨wi, hwi⟩ := hMk_dvd i hilt
      have hxi : xk = s i * (xk / s i) + target i := by
        rw [← hxk i hilt]
        exact (div_add_mod_pam xk (s i)).symm
      refine ((div_mod_eq_iff (q := xk / s i + wi * (u * δmod)) (htarget_lt i)).mpr ?_).2
      calc x'
        _ = (s i * (xk / s i) + target i) + (s i * wi) * (u * δmod) := by
            dsimp only [x']
            rw [← hxi, hwi]
        _ = s i * (xk / s i + wi * (u * δmod)) + target i := by ring
    · refine ((div_mod_eq_iff (q := xk / s i + 1 + v * δmod) (htarget_lt i)).mpr ?_).2
      calc x'
        _ = xk + (u * Mk) * δmod := by dsimp only [x']; ring
        _ = xk + (v * s i + 1) * δmod := by rw [huv]
        _ = (xk + δmod) + s i * (v * δmod) := by ring
        _ = (s i * (xk / s i + 1) + target i) + s i * (v * δmod) := by rw [hxδ]
        _ = s i * (xk / s i + 1 + v * δmod) + target i := by ring

/-- Concatenate two $\beta$-coded sequences of lengths `n₁` and `n₂` in `PAM M`. -/
theorem mBeta_concat (n₁ c₁ d₁ n₂ c₂ d₂ : PAM M) :
    ∃ c' d' : PAM M,
      (∀ i < n₁, mBeta c' d' i = mBeta c₁ d₁ i) ∧
      (∀ j < n₂, mBeta c' d' (n₁ + j) = mBeta c₂ d₂ j) := by
  have hdef : PADef1 (fun k : PAM M ↦
      ∃ c' d' : PAM M,
        (∀ i < n₁, mBeta c' d' i = mBeta c₁ d₁ i) ∧
        (∀ j < k, mBeta c' d' (n₁ + j) = mBeta c₂ d₂ j)) := by
    have hp1 : PADefN 3 (fun a : Fin 3 → PAM M ↦ ∀ i : PAM M, i < n₁ →
        mBeta (a 1) (a 2) i = mBeta c₁ d₁ i) := by
      refine paDefN_congr (fun a ↦ ?_)
        (paDef_all (paDef_imp (paDef_lt (paFun_proj 3) (paFun_const n₁))
          (paDef_eq
            (paFun_mBeta (paFun_proj 1) (paFun_proj 2) (paFun_proj 3))
            (paFun_mBeta (paFun_const c₁) (paFun_const d₁) (paFun_proj 3)))))
      simp [Fin.snoc]; rfl
    have hp2 : PADefN 3 (fun a : Fin 3 → PAM M ↦ ∀ j : PAM M, j < a 0 →
        mBeta (a 1) (a 2) (n₁ + j) = mBeta c₂ d₂ j) := by
      refine paDefN_congr (fun a ↦ ?_)
        (paDef_all (paDef_imp (paDef_lt (paFun_proj 3) (paFun_proj 0))
          (paDef_eq
            (paFun_mBeta (paFun_proj 1) (paFun_proj 2)
              (paFun_add (paFun_const n₁) (paFun_proj 3)))
            (paFun_mBeta (paFun_const c₂) (paFun_const d₂) (paFun_proj 3)))))
      simp [Fin.snoc]; rfl
    refine paDefN_congr (fun a ↦ ?_) (paDef_ex (paDef_ex (paDef_and hp1 hp2)))
    simp [Fin.snoc]
  refine ind1 hdef ⟨c₁, d₁, fun _ _ ↦ rfl, fun _ hj ↦ absurd hj (not_lt_zero_pam _)⟩
    (fun k ⟨c', d', h1, h2⟩ ↦ ?_) n₂
  obtain ⟨c'', d'', hprev, hlast⟩ := mBeta_snoc (n₁ + k) c' d' (mBeta c₂ d₂ k)
  refine ⟨c'', d'', fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hprev i (lt_of_lt_of_le hi (le_add_right_pam n₁ k)), h1 i hi]
  · rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hj) with hjlt | rfl
    · rw [hprev (n₁ + j) (add_lt_add_left_pam hjlt n₁), h2 j hjlt]
    · exact hlast

/-! ## Section 6: Internal Base-2 Exponentiation (`mPow2`) and Unary Blocks (`mRep0`, `mRep1`) -/

end Model
end PAM

/-! ## Section 7: Internal Turing Machine Execution in `PAM M` -/

section Execution
variable {M : Type*} [PAStructure M] [PAModel M]
open PAM


end Execution

/-! ## Section 8: Internal `ZF` Formula Constructors and `paZFInconsistent` in `PAM M` -/

section ZFInternal
variable {M : Type*} [PAStructure M] [PAModel M]
open PAM

end ZFInternal

end Turing.ClassicalProof.Arithmetic
