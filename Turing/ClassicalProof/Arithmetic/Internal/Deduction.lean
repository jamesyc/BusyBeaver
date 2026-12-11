/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.ClassicalProof.Arithmetic.Internal.SyntaxTransform

/-! Internal natural deduction for coded formulas and finite sequences of assumptions. -/

@[expose] public section

namespace Turing.ClassicalProof.Arithmetic.Internal

open Turing.ClassicalProof.Arithmetic
open Turing.ClassicalProof.Arithmetic.PAM

/-! ## 1. Definability Substitution Helpers (`paDef_subst1`, `paDef_subst2`) -/

section DefHelpers

variable {M : Type} [PAStructure M] [PAModel M]

-- Private `PAFormula` variable-renaming helpers mirroring
-- the arithmetic model interface.
private def renameAllTerm'' (σ : ℕ → ℕ) : PATerm → PATerm
  | .var x => .var (σ x)
  | .zero => .zero
  | .succ t => .succ (renameAllTerm'' σ t)
  | .add t₁ t₂ => .add (renameAllTerm'' σ t₁) (renameAllTerm'' σ t₂)
  | .mul t₁ t₂ => .mul (renameAllTerm'' σ t₁) (renameAllTerm'' σ t₂)

private def renameAllFormula'' (σ : ℕ → ℕ) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (renameAllTerm'' σ t₁) (renameAllTerm'' σ t₂)
  | .and φ ψ => .and (renameAllFormula'' σ φ) (renameAllFormula'' σ ψ)
  | .or φ ψ => .or (renameAllFormula'' σ φ) (renameAllFormula'' σ ψ)
  | .imp φ ψ => .imp (renameAllFormula'' σ φ) (renameAllFormula'' σ ψ)
  | .all x φ => .all (σ x) (renameAllFormula'' σ φ)
  | .ex x φ => .ex (σ x) (renameAllFormula'' σ φ)

omit [PAModel M] in
private theorem evalIn_renameAllTerm'' (σ : ℕ → ℕ) (u : ℕ → PAM M) (t : PATerm) :
    PATerm.evalIn u (renameAllTerm'' σ t) = PATerm.evalIn (u ∘ σ) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

omit [PAModel M] in
private theorem holdsIn_renameAllFormula'' {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    (u : ℕ → PAM M) (φ : PAFormula) :
    PAFormula.HoldsIn u (renameAllFormula'' σ φ) ↔ PAFormula.HoldsIn (u ∘ σ) φ := by
  induction φ generalizing u with
  | bot => exact Iff.rfl
  | eq _ _ => simp only [renameAllFormula'', PAFormula.HoldsIn, evalIn_renameAllTerm'']
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ u) (ih₂ u)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ u) (ih₂ u)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ u) (ih₂ u)
  | all x φ ih =>
    simp only [renameAllFormula'', PAFormula.HoldsIn]
    refine forall_congr' fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]
  | ex x φ ih =>
    simp only [renameAllFormula'', PAFormula.HoldsIn]
    refine exists_congr fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]

omit [PAStructure M] [PAModel M] in
private theorem paEnv_lt'' {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : x < k) :
    paEnv v args x = args ⟨x, h⟩ :=
  dite_eq_left h

omit [PAStructure M] [PAModel M] in
private theorem paEnv_ge'' {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : ¬ x < k) :
    paEnv v args x = v x :=
  dite_eq_right h

omit [PAModel M] in
theorem paDef_subst1 {P : PAM M → Prop} (hP : PADef1 P) {k : ℕ}
    {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs ↦ P (f xs)) := by
  rcases hP with ⟨φ, v, hφ⟩
  let σ : ℕ → ℕ := fun | 0 => k | j + 1 => j + (k + 1)
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    match x, y with
    | 0, 0 => rfl
    | 0, m + 1 => simp [σ] at hxy; omega
    | m + 1, 0 => simp [σ] at hxy; omega
    | m + 1, n + 1 => simp [σ] at hxy; omega
  let v' : ℕ → PAM M := fun z ↦ v (z - k)
  have hlast : PADefN (k + 1) (fun ys : Fin (k + 1) → PAM M ↦ P (ys (Fin.last k))) := by
    refine ⟨renameAllFormula'' σ φ, v', fun ys ↦ ?_⟩
    rw [holdsIn_renameAllFormula'' hσ_inj]
    let args1 : Fin 1 → PAM M := fun _ ↦ ys (Fin.last k)
    have hcon : PAFormula.HoldsIn (paEnv v' ys ∘ σ) φ ↔ PAFormula.HoldsIn (paEnv v args1) φ := by
      refine holdsIn_congr fun z _ ↦ ?_
      match z with
      | 0 =>
        simp only [Function.comp_apply, σ]
        rw [paEnv_lt'' _ _ (Nat.lt_succ_self k), paEnv_lt'' _ _ (by decide : 0 < 1)]
        rfl
      | m + 1 =>
        simp only [Function.comp_apply, σ]
        have h1 : ¬ (m + (k + 1) < k + 1) := by omega
        have h2 : ¬ (m + 1 < 1) := by omega
        rw [paEnv_ge'' _ _ h1, paEnv_ge'' _ _ h2]
        dsimp only [v']; congr 1; omega
    exact hcon.trans (hφ args1)
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_and hf hlast))
  constructor
  · rintro ⟨a, ha, hPa⟩
    rw [Fin.snoc_last, Fin.init_snoc] at ha
    rw [Fin.snoc_last] at hPa
    rwa [← ha]
  · intro hPf
    refine ⟨f xs, ?_, ?_⟩
    · rw [Fin.snoc_last, Fin.init_snoc]
    · rw [Fin.snoc_last]; exact hPf

omit [PAModel M] in
theorem paDef_subst2 {P : PAM M → PAM M → Prop}
    (hP : PADefN 2 (fun xs : Fin 2 → PAM M ↦ P (xs 0) (xs 1)))
    {k : ℕ} {f₁ f₂ : (Fin k → PAM M) → PAM M}
    (hf₁ : PAFunN k f₁) (hf₂ : PAFunN k f₂) :
    PADefN k (fun xs ↦ P (f₁ xs) (f₂ xs)) := by
  rcases hP with ⟨φ, v, hφ⟩
  let σ : ℕ → ℕ := fun | 0 => k | 1 => k + 1 | j + 2 => j + (k + 2)
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    match x, y with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => simp [σ] at hxy
    | 1, 0 => simp [σ] at hxy
    | 0, m + 2 | 1, m + 2 | m + 2, 0 | m + 2, 1 | m + 2, _ + 2 => simp [σ] at hxy; omega
  let v' : ℕ → PAM M := fun z ↦ v (z - k)
  have htail : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
      P (zs (Fin.last k).castSucc) (zs (Fin.last (k + 1)))) := by
    refine ⟨renameAllFormula'' σ φ, v', fun zs ↦ ?_⟩
    rw [holdsIn_renameAllFormula'' hσ_inj]
    let args2 : Fin 2 → PAM M :=
      fun j ↦ match j with | ⟨0, _⟩ => zs (Fin.last k).castSucc | ⟨1, _⟩ => zs (Fin.last (k + 1))
    have hcon : PAFormula.HoldsIn (paEnv v' zs ∘ σ) φ ↔ PAFormula.HoldsIn (paEnv v args2) φ := by
      refine holdsIn_congr fun z _ ↦ ?_
      match z with
      | 0 =>
        simp only [Function.comp_apply, σ]
        rw [paEnv_lt'' _ _ (by omega : k < k + 2), paEnv_lt'' _ _ (by decide : 0 < 2)]
        rfl
      | 1 =>
        simp only [Function.comp_apply, σ]
        rw [paEnv_lt'' _ _ (Nat.lt_succ_self (k + 1)), paEnv_lt'' _ _ (by decide : 1 < 2)]
        rfl
      | m + 2 =>
        simp only [Function.comp_apply, σ]
        have h1 : ¬ (m + (k + 2) < k + 2) := by omega
        have h2 : ¬ (m + 2 < 2) := by omega
        rw [paEnv_ge'' _ _ h1, paEnv_ge'' _ _ h2]
        dsimp only [v']; congr 1; omega
    exact hcon.trans (hφ args2)
  have h1 : PADefN (k + 1) (fun ys : Fin (k + 1) → PAM M ↦
    P (ys (Fin.last k)) (f₂ (Fin.init ys))) := by
    refine paDefN_congr (fun ys ↦ ?_) (paDef_ex (paDef_and (paFun_weaken hf₂) htail))
    constructor
    · rintro ⟨a₂, ha₂, hPa⟩
      rw [Fin.snoc_last, Fin.init_snoc] at ha₂
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hPa
      dsimp only at ha₂
      rw [← ha₂]
      exact hPa
    · intro hPy
      refine ⟨f₂ (Fin.init ys), ?_, ?_⟩
      · rw [Fin.snoc_last, Fin.init_snoc]
      · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hPy
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_and hf₁ h1))
  constructor
  · rintro ⟨a₁, ha₁, hPa⟩
    rw [Fin.snoc_last, Fin.init_snoc] at ha₁ hPa
    rwa [← ha₁]
  · intro hPx
    refine ⟨f₁ xs, ?_, ?_⟩
    · rw [Fin.snoc_last, Fin.init_snoc]
    · rw [Fin.snoc_last, Fin.init_snoc]; exact hPx

end DefHelpers

/-! ## 2. Contexts and Renaming Map on Contexts -/

section Contexts

variable {M : Type} [PAStructure M] [PAModel M]

/-- Context membership (`φ ∈ Γ`), encoded via `fListHasA φ Γ = 1`. -/
def ctxMemA (φ Γ : PAM M) : Prop := fListHasA φ Γ = 1

/-- Context inclusion `Γ ⊆ Δ`. -/
def CtxSubsetA (Γ Δ : PAM M) : Prop := ∀ φ : PAM M, ctxMemA φ Γ → ctxMemA φ Δ

/-- Variable freshness across a context: `x` is not free in any `φ ∈ Γ`. -/
def CtxFreshA (x Γ : PAM M) : Prop := ∀ φ : PAM M, ctxMemA φ Γ → hasFreeA x φ = 0

theorem paDef_ctxMemA {k : ℕ} {fφ fΓ : (Fin k → PAM M) → PAM M}
    (hφ : PAFunN k fφ) (hΓ : PAFunN k fΓ) :
    PADefN k (fun xs ↦ ctxMemA (fφ xs) (fΓ xs)) :=
  paDef_eq (paFun_fListHasA hφ hΓ) (paFun_const 1)

theorem paDef_ctxSubsetA {k : ℕ} {fΓ fΔ : (Fin k → PAM M) → PAM M}
    (hΓ : PAFunN k fΓ) (hΔ : PAFunN k fΔ) :
    PADefN k (fun xs ↦ CtxSubsetA (fΓ xs) (fΔ xs)) := by
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_ctxMemA (paFun_proj (Fin.last k)) (paFun_weaken hΓ))
    (paDef_ctxMemA (paFun_proj (Fin.last k)) (paFun_weaken hΔ))))
  simp only [Fin.snoc_last, Fin.init_snoc]; exact Iff.rfl

theorem paDef_ctxFreshA {k : ℕ} {fx fΓ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hΓ : PAFunN k fΓ) :
    PADefN k (fun xs ↦ CtxFreshA (fx xs) (fΓ xs)) := by
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_ctxMemA (paFun_proj (Fin.last k)) (paFun_weaken hΓ))
    (paDef_eq (paFun_hasFreeA (paFun_weaken hx) (paFun_proj (Fin.last k))) (paFun_const 0))))
  simp only [Fin.snoc_last, Fin.init_snoc]; exact Iff.rfl

@[simp] theorem ctxMemA_zero_iff (φ : PAM M) : ctxMemA φ 0 ↔ False := by
  simp [ctxMemA, one_ne_zero_pam.symm]

@[simp] theorem ctxMemA_cons_iff (φ ψ Γ : PAM M) :
    ctxMemA φ (fConsA ψ Γ) ↔ φ = ψ ∨ ctxMemA φ Γ := by
  unfold ctxMemA
  rw [fListHasA_cons, bOrA_eq_one_iff]
  constructor
  · rintro (hne | hΓ)
    · exact Or.inl (not_not.mp ((not_congr (bEqA_zero_iff φ ψ)).mp hne))
    · rcases fListHasA_bit φ Γ with h0 | h1
      · exact absurd h0 hΓ
      · exact Or.inr h1
  · rintro (rfl | h1)
    · exact Or.inl ((not_congr (bEqA_zero_iff φ φ)).mpr (not_not.mpr rfl))
    · exact Or.inr (by rw [h1]; exact one_ne_zero_pam)

theorem ctxMemA_head (ψ Γ : PAM M) : ctxMemA ψ (fConsA ψ Γ) :=
  (ctxMemA_cons_iff ψ ψ Γ).mpr (Or.inl rfl)

theorem ctxMemA_tail {φ ψ Γ : PAM M} (h : ctxMemA φ Γ) : ctxMemA φ (fConsA ψ Γ) :=
  (ctxMemA_cons_iff φ ψ Γ).mpr (Or.inr h)

theorem ctxFreshA_cons_iff (x ψ Γ : PAM M) :
    CtxFreshA x (fConsA ψ Γ) ↔ hasFreeA x ψ = 0 ∧ CtxFreshA x Γ := by
  constructor
  · intro h
    refine ⟨h ψ (ctxMemA_head ψ Γ), fun φ hφ ↦ h φ (ctxMemA_tail hφ)⟩
  · rintro ⟨hψ, hΓ⟩ φ hφ
    rcases (ctxMemA_cons_iff φ ψ Γ).mp hφ with rfl | hmem
    · exact hψ
    · exact hΓ φ hmem

def listLenStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) 0 rt ∧ res = rt + 1)

theorem listLenStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listLenStep L₁ c arg res) : listLenStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listLenStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listLenStep L₁ c arg r₁) (h2 : listLenStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listLenSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listLenStep
  mono := listLenStep_mono
  det := listLenStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken (paFun_fListTailA hfc))
            (paFun_const 0) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr) (paFun_add (paFun_proj (Fin.last 3)) (paFun_const 1))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listLenStep) listLenStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) 0
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listLenStep) listLenStep_mono ht1 hl1 c arg (rt + 1)
          (fListTailA_lt hc) (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Length of an internal variable list code. -/
noncomputable def fListLenA (c : PAM M) : PAM M :=
  (listLenSpec M).eval c 0

theorem paFun_fListLenA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListLenA (fc xs)) :=
  (listLenSpec M).paFun_app hc (paFun_const 0)

def listGetStep (L : PAM M → PAM M → PAM M → Prop) (c idx res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ((idx = 0 ∧ res = fListHeadA c) ∨
    (idx ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) (idx - 1) rt ∧ res = rt)))

theorem listGetStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c idx res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listGetStep L₁ c idx res) : listGetStep L₂ c idx res := by
  rcases h with h0 | ⟨hc, hbase | ⟨hne, rt, hrt, hr⟩⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, Or.inl hbase⟩
  · exact Or.inr ⟨hc, Or.inr ⟨hne, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩⟩

theorem listGetStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c idx r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listGetStep L₁ c idx r₁) (h2 : listGetStep L₂ c idx r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, ⟨hi, rfl⟩ | ⟨hne, rt1, hrt1, rfl⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩ <;> [rfl; exact absurd hc hc2]
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hne2, _⟩⟩
    · exact absurd hc2 hc
    · rfl
    · exact absurd hi hne2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨hi2, _⟩ | ⟨_, rt2, hrt2, rfl⟩⟩
    · exact absurd hc2 hc
    · exact absurd hi2 hne
    · exact hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2

noncomputable def listGetSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listGetStep
  mono := listGetStep_mono
  det := listGetStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfi := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_or
          (paDef_and (paDef_eq hfi (paFun_const 0)) (paDef_eq hfr (paFun_fListHeadA hfc)))
          (paDef_and (paDef_not (paDef_eq hfi (paFun_const 0)))
            (paDef_ex (paDef_and
              (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
                (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
                (paFun_weaken (paFun_fListTailA hfc))
                (paFun_sub (paFun_weaken hfi) (paFun_const 1)) (paFun_proj (Fin.last 3)))
              (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3))))))))
  step_ex c idx ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listGetStep) listGetStep_mono c idx 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · by_cases hi : idx = 0
      · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_singleton (Step := listGetStep) listGetStep_mono c idx (fListHeadA c)
            (Or.inr ⟨hc, Or.inl ⟨hi, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩
      · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) (idx - 1)
        obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_extend1 (Step := listGetStep) listGetStep_mono ht1 hl1 c idx rt
            (fListTailA_lt hc) (fun _ hl ↦ Or.inr ⟨hc, Or.inr ⟨hi, rt, hl, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩

/-- Element at 0-based index `idx` of internal variable list `c` (`0` if out of bounds). -/
noncomputable def fListGetA (c idx : PAM M) : PAM M :=
  (listGetSpec M).eval c idx

theorem paFun_fListGetA {k : ℕ} {fc fidx : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hidx : PAFunN k fidx) :
    PAFunN k (fun xs ↦ fListGetA (fc xs) (fidx xs)) :=
  (listGetSpec M).paFun_app hc hidx

def listSetStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ (((mUnpair arg).1 = 0 ∧ res = fConsA (mUnpair arg).2 (fListTailA c)) ∨
    ((mUnpair arg).1 ≠ 0 ∧ ∃ rt : PAM M,
      L (fListTailA c) (mPair ((mUnpair arg).1 - 1) (mUnpair arg).2) rt ∧
      res = fConsA (fListHeadA c) rt)))

theorem listSetStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listSetStep L₁ c arg res) : listSetStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hb | ⟨hne, rt, hrt, hr⟩⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, Or.inl hb⟩
  · exact Or.inr ⟨hc, Or.inr ⟨hne, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩⟩

theorem listSetStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listSetStep L₁ c arg r₁) (h2 : listSetStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, ⟨hi, rfl⟩ | ⟨hne, rt1, hrt1, rfl⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩ <;> [rfl; exact absurd hc hc2]
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hne2, _⟩⟩
    · exact absurd hc2 hc
    · rfl
    · exact absurd hi hne2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, ⟨hi2, _⟩ | ⟨_, rt2, hrt2, rfl⟩⟩
    · exact absurd hc2 hc
    · exact absurd hi2 hne
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listSetSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listSetStep
  mono := listSetStep_mono
  det := listSetStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have hi := paFun_mUnpair_fst hfa
    have hy := paFun_mUnpair_snd hfa
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_or
          (paDef_and (paDef_eq hi (paFun_const 0))
            (paDef_eq hfr (paFun_fConsA hy (paFun_fListTailA hfc))))
          (paDef_and (paDef_not (paDef_eq hi (paFun_const 0)))
            (paDef_ex (paDef_and
              (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
                (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
                (paFun_weaken (paFun_fListTailA hfc))
                (paFun_mPair (paFun_sub (paFun_weaken hi) (paFun_const 1)) (paFun_weaken hy))
                (paFun_proj (Fin.last 3)))
              (paDef_eq (paFun_weaken hfr)
                (paFun_fConsA (paFun_weaken (paFun_fListHeadA hfc)) (paFun_proj (Fin.last 3)))))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listSetStep) listSetStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · by_cases hi : (mUnpair arg).1 = 0
      · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_singleton (Step := listSetStep) listSetStep_mono c arg
            (fConsA (mUnpair arg).2 (fListTailA c)) (Or.inr ⟨hc, Or.inl ⟨hi, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩
      · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ :=
          ih (fListTailA c) (fListTailA_lt hc) (mPair ((mUnpair arg).1 - 1) (mUnpair arg).2)
        obtain ⟨n, a, d, res, ht, hb, _⟩ :=
          treeTrace_extend1 (Step := listSetStep) listSetStep_mono ht1 hl1 c arg
            (fConsA (fListHeadA c) rt) (fListTailA_lt hc)
            (fun _ hl ↦ Or.inr ⟨hc, Or.inr ⟨hi, rt, hl, rfl⟩⟩)
        exact ⟨n, a, d, res, ht, hb⟩

/-- Set element at 0-based index `idx` of internal variable list `c` to `y` (no-op if `c = 0`). -/
noncomputable def fListSetA (c idx y : PAM M) : PAM M :=
  (listSetSpec M).eval c (mPair idx y)

theorem paFun_fListSetA {k : ℕ} {fc fidx fy : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hidx : PAFunN k fidx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ fListSetA (fc xs) (fidx xs) (fy xs)) :=
  (listSetSpec M).paFun_app hc (paFun_mPair hidx hy)

end Contexts

/-! ## 3. Derived Connectives and Internal `ZFAxA` -/

section ZFAxioms

variable {M : Type} [PAStructure M] [PAModel M]

/-- Internal `¬ φ`. -/
noncomputable def fNegA (φ : PAM M) : PAM M := fImpA φ (fBotA M)

theorem paFun_fNegA {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fNegA (f xs)) :=
  paFun_fImpA hf (paFun_const 0)

end ZFAxioms

/-! ## 4. Internal 15-Rule Natural Deduction (`NDStepA`, `NDProvA`, `ndProvA_strong_ind`) -/

section ND

variable {M : Type} [PAStructure M] [PAModel M]

/-- Single inference step for the 15-rule extended natural deduction system inside `PAM M`. -/
def NDStepA (Ax : PAM M → Prop) (L : PAM M → PAM M → Prop) (Γ φ : PAM M) : Prop :=
  Ax φ ∨
  ctxMemA φ Γ ∨
  (∃ Γ' : PAM M, CtxSubsetA Γ' Γ ∧ L Γ' φ) ∨
  (∃ ψ χ : PAM M, φ = fImpA ψ χ ∧ L (fConsA ψ Γ) χ) ∨
  (∃ ψ : PAM M, L Γ (fImpA ψ φ) ∧ L Γ ψ) ∨
  (∃ ψ : PAM M, φ = fImpA (fBotA M) ψ) ∨
  (∃ ψ : PAM M, φ = fImpA (fNegA (fNegA ψ)) ψ) ∨
  (∃ x ψ : PAM M, φ = fAllA x ψ ∧ CtxFreshA x Γ ∧ L Γ ψ) ∨
  (∃ x y ψ : PAM M, φ = substA x y ψ ∧ hasBoundA x ψ = 0 ∧ hasBoundA y ψ = 0 ∧
    L Γ (fAllA x ψ)) ∨
  (∃ x ψ χ : PAM M, φ = fImpA (fAllA x (fImpA ψ χ)) (fImpA (fAllA x ψ) (fAllA x χ))) ∨
  (∃ x : PAM M, φ = fEqA x x) ∨
  (∃ x y z : PAM M, φ = fImpA (fEqA x y) (fImpA (fEqA x z) (fEqA y z))) ∨
  (∃ x y z : PAM M, φ = fImpA (fEqA x y) (fImpA (fMemA x z) (fMemA y z))) ∨
  (∃ x y z : PAM M, φ = fImpA (fEqA x y) (fImpA (fMemA z x) (fMemA z y))) ∨
  (∃ x y p xs idx : PAM M, idx < fListLenA xs ∧ fListGetA xs idx = x ∧
    φ = fImpA (fEqA x y) (fImpA (fPredA p xs) (fPredA p (fListSetA xs idx y))))

theorem ndStepA_mono {Ax : PAM M → Prop} {L₁ L₂ : PAM M → PAM M → Prop} {Γ φ : PAM M}
    (hm : ∀ Γ' φ', L₁ Γ' φ' → L₂ Γ' φ')
    (h : NDStepA Ax L₁ Γ φ) : NDStepA Ax L₂ Γ φ := by
  rcases h with h1 | h2 | ⟨Γ', hs, hl⟩ | ⟨ψ, χ, hφ, hl⟩ | ⟨ψ, hl1, hl2⟩ | h6 | h7 |
      ⟨x, ψ, hφ, hfr, hl⟩ | ⟨x, y, ψ, hφ, hbx, hby, hl⟩ | h10 | h11 | h12 | h13 | h14 | h15
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨Γ', hs, hm _ _ hl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, χ, hφ, hm _ _ hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, hm _ _ hl1, hm _ _ hl2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ψ, hφ, hfr,
      hm _ _ hl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x, y, ψ, hφ, hbx, hby, hm _ _ hl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h10)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h11))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h12)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h13))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl h14)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr h15)))))))))))))

/-- Valid `β`-coded natural deduction trace `(n, a, d)` under axiom predicate `Ax`. -/
def IsNDTraceA (Ax : PAM M → Prop) (n a d : PAM M) : Prop :=
  ∀ i : PAM M, i < n →
    let e := mBeta a d i
    NDStepA Ax (fun Γ' φ' ↦ ∃ j : PAM M, j < i ∧ mBeta a d j = mPair Γ' φ')
      (mUnpair e).1 (mUnpair e).2

/-- Internal natural-deduction provability `Γ ⊢ φ` from axiom predicate `Ax` inside `PAM M`. -/
def NDProvA (Ax : PAM M → Prop) (Γ φ : PAM M) : Prop :=
  ∃ n a d : PAM M, IsNDTraceA Ax (n + 1) a d ∧ mBeta a d n = mPair Γ φ

/-! ### Closure Rules for All 15 `NDProvA` Constructors -/

/-! ### Derived Natural Deduction Helpers -/

/-! ### First-Order Definability of `IsNDTraceA` and `ndProvA_strong_ind` -/

theorem paDef_ndStepA {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {k : ℕ} {fa fd fi fΓ fφ : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hi : PAFunN k fi)
    (hΓ : PAFunN k fΓ) (hφ : PAFunN k fφ) :
    PADefN k (fun xs ↦
      NDStepA Ax (fun Γ' φ' ↦ ∃ j : PAM M, j < fi xs ∧ mBeta (fa xs) (fd xs) j = mPair Γ' φ')
        (fΓ xs) (fφ xs)) := by
  let lookupDef {m : ℕ} (ga gd gi gΓ gφ : (Fin m → PAM M) → PAM M)
      (hga : PAFunN m ga) (hgd : PAFunN m gd) (hgi : PAFunN m gi)
      (hgΓ : PAFunN m gΓ) (hgφ : PAFunN m gφ) :
      PADefN m (fun ys ↦ ∃ j : PAM M,
        j < gi ys ∧ mBeta (ga ys) (gd ys) j = mPair (gΓ ys) (gφ ys)) := by
    refine paDefN_congr (fun ys ↦ ?_) (paDef_ex (paDef_and
      (paDef_lt (paFun_proj (Fin.last m)) (paFun_weaken hgi))
      (paDef_eq
        (paFun_mBeta (paFun_weaken hga) (paFun_weaken hgd) (paFun_proj (Fin.last m)))
        (paFun_mPair (paFun_weaken hgΓ) (paFun_weaken hgφ)))))
    simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl
  have d1 : PADefN k (fun xs ↦ Ax (fφ xs)) := paDef_subst1 hAx hφ
  have d2 : PADefN k (fun xs ↦ ctxMemA (fφ xs) (fΓ xs)) := paDef_ctxMemA hφ hΓ
  have d3 : PADefN k (fun xs ↦ ∃ Γ' : PAM M, CtxSubsetA Γ' (fΓ xs) ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair Γ' (fφ xs)) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_and
        (paDef_ctxSubsetA (paFun_proj (Fin.last k)) (paFun_weaken hΓ))
        (lookupDef _ _ _ _ _ (paFun_weaken ha) (paFun_weaken hd) (paFun_weaken hi)
          (paFun_proj (Fin.last k)) (paFun_weaken hφ))))
  have d4 : PADefN k (fun xs ↦ ∃ ψ χ : PAM M, fφ xs = fImpA ψ χ ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fConsA ψ (fΓ xs)) χ) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_and
        (paDef_eq (paFun_weaken (paFun_weaken hφ))
          (paFun_fImpA (paFun_proj (Fin.last k).castSucc) (paFun_proj (Fin.last (k + 1)))))
        (lookupDef _ _ _ _ _ (paFun_weaken (paFun_weaken ha)) (paFun_weaken (paFun_weaken hd))
          (paFun_weaken (paFun_weaken hi))
          (paFun_fConsA (paFun_proj (Fin.last k).castSucc) (paFun_weaken (paFun_weaken hΓ)))
          (paFun_proj (Fin.last (k + 1)))))))
  have d5 : PADefN k (fun xs ↦ ∃ ψ : PAM M,
      (∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) (fImpA ψ (fφ xs))) ∧
      (∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) ψ)) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_and
        (lookupDef _ _ _ _ _ (paFun_weaken ha) (paFun_weaken hd) (paFun_weaken hi)
          (paFun_weaken hΓ) (paFun_fImpA (paFun_proj (Fin.last k)) (paFun_weaken hφ)))
        (lookupDef _ _ _ _ _ (paFun_weaken ha) (paFun_weaken hd) (paFun_weaken hi)
          (paFun_weaken hΓ) (paFun_proj (Fin.last k)))))
  have d6 : PADefN k (fun xs ↦ ∃ ψ : PAM M, fφ xs = fImpA (fBotA M) ψ) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_eq (paFun_weaken hφ) (paFun_fImpA (paFun_const (fBotA M))
        (paFun_proj (Fin.last k)))))
  have d7 : PADefN k (fun xs ↦ ∃ ψ : PAM M, fφ xs = fImpA (fNegA (fNegA ψ)) ψ) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_eq (paFun_weaken hφ)
        (paFun_fImpA (paFun_fNegA (paFun_fNegA (paFun_proj (Fin.last k))))
          (paFun_proj (Fin.last k)))))
  have d8 : PADefN k (fun xs ↦ ∃ x ψ : PAM M, fφ xs = fAllA x ψ ∧ CtxFreshA x (fΓ xs) ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) ψ) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_and
        (paDef_eq (paFun_weaken (paFun_weaken hφ))
          (paFun_fAllA (paFun_proj (Fin.last k).castSucc) (paFun_proj (Fin.last (k + 1)))))
        (paDef_and
          (paDef_ctxFreshA (paFun_proj (Fin.last k).castSucc) (paFun_weaken (paFun_weaken hΓ)))
          (lookupDef _ _ _ _ _ (paFun_weaken (paFun_weaken ha)) (paFun_weaken (paFun_weaken hd))
            (paFun_weaken (paFun_weaken hi)) (paFun_weaken (paFun_weaken hΓ))
            (paFun_proj (Fin.last (k + 1))))))))
  have d9 : PADefN k (fun xs ↦ ∃ x y ψ : PAM M, fφ xs = substA x y ψ ∧
      hasBoundA x ψ = 0 ∧ hasBoundA y ψ = 0 ∧
      ∃ j < fi xs, mBeta (fa xs) (fd xs) j = mPair (fΓ xs) (fAllA x ψ)) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_and
        (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
          (paFun_substA (paFun_proj (Fin.last k).castSucc.castSucc)
            (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))))
        (paDef_and
          (paDef_eq (paFun_hasBoundA (paFun_proj (Fin.last k).castSucc.castSucc)
            (paFun_proj (Fin.last (k + 2)))) (paFun_const 0))
          (paDef_and
            (paDef_eq (paFun_hasBoundA (paFun_proj (Fin.last (k + 1)).castSucc)
              (paFun_proj (Fin.last (k + 2)))) (paFun_const 0))
            (lookupDef _ _ _ _ _ (paFun_weaken (paFun_weaken (paFun_weaken ha)))
              (paFun_weaken (paFun_weaken (paFun_weaken hd)))
              (paFun_weaken (paFun_weaken (paFun_weaken hi)))
              (paFun_weaken (paFun_weaken (paFun_weaken hΓ)))
              (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc)
                (paFun_proj (Fin.last (k + 2)))))))))))
  have d10 : PADefN k (fun xs ↦ ∃ x ψ χ : PAM M,
      fφ xs = fImpA (fAllA x (fImpA ψ χ)) (fImpA (fAllA x ψ) (fAllA x χ))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc)
            (paFun_fImpA (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))))
          (paFun_fImpA
            (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
              1)).castSucc))
            (paFun_fAllA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
              2))))))))))
  have d11 : PADefN k (fun xs ↦ ∃ x : PAM M, fφ xs = fEqA x x) :=
    paDefN_congr (fun xs ↦ by simp only [Fin.snoc_last, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_ex (paDef_eq (paFun_weaken hφ)
        (paFun_fEqA (paFun_proj (Fin.last k)) (paFun_proj (Fin.last k)))))
  have d12 : PADefN k (fun xs ↦ ∃ x y z : PAM M,
      fφ xs = fImpA (fEqA x y) (fImpA (fEqA x z) (fEqA y z))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
            1)).castSucc))
          (paFun_fImpA
            (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k + 2))))
            (paFun_fEqA (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k +
              2))))))))))
  have d13 : PADefN k (fun xs ↦ ∃ x y z : PAM M,
      fφ xs = fImpA (fEqA x y) (fImpA (fMemA x z) (fMemA y z))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
            1)).castSucc))
          (paFun_fImpA
            (paFun_fMemA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
              2))))
            (paFun_fMemA (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k +
              2))))))))))
  have d14 : PADefN k (fun xs ↦ ∃ x y z : PAM M,
      fφ xs = fImpA (fEqA x y) (fImpA (fMemA z x) (fMemA z y))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_eq (paFun_weaken (paFun_weaken (paFun_weaken hφ)))
        (paFun_fImpA
          (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc) (paFun_proj (Fin.last (k +
            1)).castSucc))
          (paFun_fImpA
            (paFun_fMemA (paFun_proj (Fin.last (k +
              2))) (paFun_proj (Fin.last k).castSucc.castSucc))
            (paFun_fMemA (paFun_proj (Fin.last (k + 2))) (paFun_proj (Fin.last (k +
              1)).castSucc))))))))
  have d15 : PADefN k (fun xs ↦ ∃ x y p xs₀ idx : PAM M,
      idx < fListLenA xs₀ ∧ fListGetA xs₀ idx = x ∧
      fφ xs = fImpA (fEqA x y) (fImpA (fPredA p xs₀) (fPredA p (fListSetA xs₀ idx y)))) :=
    paDefN_congr
      (fun xs ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
        try exact Iff.rfl)
      (paDef_ex (paDef_ex (paDef_ex (paDef_ex (paDef_ex (paDef_and
        (paDef_lt (paFun_proj (Fin.last (k + 4)))
          (paFun_fListLenA (paFun_proj (Fin.last (k + 3)).castSucc)))
        (paDef_and
          (paDef_eq
            (paFun_fListGetA (paFun_proj (Fin.last (k + 3)).castSucc) (paFun_proj (Fin.last (k +
              4))))
            (paFun_proj (Fin.last k).castSucc.castSucc.castSucc.castSucc))
          (paDef_eq
            (paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken hφ)))))
            (paFun_fImpA
              (paFun_fEqA (paFun_proj (Fin.last k).castSucc.castSucc.castSucc.castSucc)
                (paFun_proj (Fin.last (k + 1)).castSucc.castSucc.castSucc))
              (paFun_fImpA
                (paFun_fPredA (paFun_proj (Fin.last (k + 2)).castSucc.castSucc)
                  (paFun_proj (Fin.last (k + 3)).castSucc))
                (paFun_fPredA (paFun_proj (Fin.last (k + 2)).castSucc.castSucc)
                  (paFun_fListSetA (paFun_proj (Fin.last (k + 3)).castSucc)
                    (paFun_proj (Fin.last (k + 4)))
                    (paFun_proj (Fin.last (k + 1)).castSucc.castSucc.castSucc)))))))))))))
  exact paDef_or d1 (paDef_or d2 (paDef_or d3 (paDef_or d4 (paDef_or d5 (paDef_or d6
    (paDef_or d7 (paDef_or d8 (paDef_or d9 (paDef_or d10 (paDef_or d11 (paDef_or d12
      (paDef_or d13 (paDef_or d14 d15)))))))))))))

theorem paDef_isNDTraceA {Ax : PAM M → Prop} (hAx : PADef1 Ax) {k : ℕ}
    {fn fa fd : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (ha : PAFunN k fa) (hd : PAFunN k fd) :
    PADefN k (fun xs ↦ IsNDTraceA Ax (fn xs) (fa xs) (fd xs)) := by
  let fe := fun ys : Fin (k + 1) → PAM M ↦
    mBeta (fa (Fin.init ys)) (fd (Fin.init ys)) (ys (Fin.last k))
  have hfe : PAFunN (k + 1) fe :=
    paFun_mBeta (paFun_weaken ha) (paFun_weaken hd) (paFun_proj (Fin.last k))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_lt (paFun_proj (Fin.last k)) (paFun_weaken hn))
    (paDef_ndStepA hAx (paFun_weaken ha) (paFun_weaken hd) (paFun_proj (Fin.last k))
      (paFun_mUnpair_fst hfe) (paFun_mUnpair_snd hfe))))
  dsimp only [fe]
  simp only [Fin.snoc_last, Fin.init_snoc]
  try exact Iff.rfl

/-- Generic first-order structural induction over internal `NDProvA` derivations. -/
theorem ndProvA_strong_ind {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {P : PAM M → PAM M → Prop}
    (hP : PADefN 2 (fun xs : Fin 2 → PAM M ↦ P (xs 0) (xs 1)))
    (hstep : ∀ Γ φ : PAM M, NDStepA Ax P Γ φ → P Γ φ)
    {Γ φ : PAM M} (hd : NDProvA Ax Γ φ) : P Γ φ := by
  obtain ⟨n, a, d, ht, hb⟩ := hd
  have hdef : PADef1 (fun i : PAM M ↦ ∀ n₀ a₀ d₀ : PAM M,
      IsNDTraceA Ax n₀ a₀ d₀ → i < n₀ →
      P (mUnpair (mBeta a₀ d₀ i)).1 (mUnpair (mBeta a₀ d₀ i)).2) := by
    let fe := fun xs : Fin 4 → PAM M ↦ mBeta (xs 2) (xs 3) (xs 0)
    have hfe : PAFunN 4 fe := paFun_mBeta (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        IsNDTraceA Ax (xs 1) (xs 2) (xs 3) → xs 0 < xs 1 →
        P (mUnpair (fe xs)).1 (mUnpair (fe xs)).2) :=
      paDef_imp (paDef_isNDTraceA hAx (paFun_proj 1) (paFun_proj 2) (paFun_proj 3))
        (paDef_imp (paDef_lt (paFun_proj 0) (paFun_proj 1))
          (paDef_subst2 hP (paFun_mUnpair_fst hfe) (paFun_mUnpair_snd hfe)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun n₀ ↦ forall_congr' fun a₀ ↦ forall_congr' fun d₀ ↦ ?_
    dsimp only [fe]
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  have hall := strong_ind1 hdef (fun i ih n₀ a₀ d₀ htr hi ↦ by
    refine hstep _ _ (ndStepA_mono (fun Γ' φ' ⟨j, hj, hbj⟩ ↦ ?_) (htr i hi))
    have hPj := ih j hj n₀ a₀ d₀ htr (lt_trans hj hi)
    simpa [hbj, mUnpair_mPair] using hPj) n (n + 1) a d ht (lt_succ_self_pam n)
  simpa [hb, mUnpair_mPair] using hall

end ND

end Turing.ClassicalProof.Arithmetic.Internal
