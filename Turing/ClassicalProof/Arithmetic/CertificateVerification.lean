/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.Arithmetic.Model.PA.Coding

/-! Formula coding, proof-certificate verification, and enumeration predicates in an arbitrary
first-order PA model. -/

@[expose] public section

namespace Turing.Arithmetic.Model

open FirstOrder FirstOrder.Language

/-! ## 2. 4-Tag Coded Calculus `C_NEQ + G_B2` and Bounded Proof Certificates `CertC` -/

section CodedCalculusA

noncomputable def cFA (A : Type) [L_arith.Structure A] : A := ofNatA A 2

noncomputable def cIA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A a b)) (ofNatA A 4)

noncomputable def cQA (A : Type) [L_arith.Structure A] (x a : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A a x)) (ofNatA A 5)

noncomputable def cMA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 6)

noncomputable def cEA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 7)

noncomputable def cAxA16A (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cQA A h (cIA A (cIA A (cQA A h a) (cFA A)) d))
    (cIA A (cIA A (cQA A h d) (cFA A)) a)

noncomputable def cAxA5'A (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cQA A d (cQA A a h)) (cQA A a (cQA A d h))

noncomputable def cAxA2A (A : Type) [L_arith.Structure A] (d h : A) : A :=
  cIA A (cQA A h (cEA A d h)) (cFA A)

noncomputable def cAxA7A (A : Type) [L_arith.Structure A] (a d h u : A) : A :=
  cIA A (cIA A (cIA A a u) d) (cIA A (cIA A d a) (cIA A h a))

noncomputable def cVMQA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cMA A d h) (cQA A a (cMA A d h))

noncomputable def cA34QA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cIA A (cQA A a (cIA A (cMA A a h) (cMA A a d)))
    (cIA A (cQA A a (cIA A (cMA A h a) (cMA A d a))) (cFA A))) (cEA A d h)

noncomputable def cHBA (A : Type) [L_arith.Structure A] (a h : A) : A :=
  cQA A h (cIA A a (cIA A (cQA A h (cIA A a (cMA A a h))) (cFA A)))

noncomputable def cSubQA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A a (cIA A (cMA A h a) (cMA A d a))

noncomputable def cHSA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A d (cIA A a (cIA A (cQA A d (cIA A (cSubQA A a d h) (cHBA A a h))) (cFA A)))

noncomputable def cHPA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A h (cIA A (cHSA A a d h) (cMA A a h))

noncomputable def cCoreQA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A a (cIA A (cHBA A a h) (cIA A (cHPA A a d h) (cFA A)))

noncomputable def cAxGA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cIA A (cVMQA A a d h) (cIA A (cA34QA A a d h) (cCoreQA A a d h))) (cFA A)

section CodecPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_left_le_cI (a b : A) : leA A a (cIA A a b) :=
  pa_le_trans hPA (pa_left_le_pairC hPA a b)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cI (a b : A) : leA A b (cIA A a b) :=
  pa_le_trans hPA (pa_right_le_pairC hPA a b)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_left_le_cQ (d a : A) : leA A d (cQA A d a) :=
  pa_le_trans hPA (pa_right_le_pairC hPA a d)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cQ (d a : A) : leA A a (cQA A d a) :=
  pa_le_trans hPA (pa_left_le_pairC hPA a d)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

end CodecPA

/-! ### `β`-Coded Hilbert Proof Certificates (`CertC` & `CProofA`) -/

/-- Valid single step at index `i` of a `β`-coded `C_NEQ + G_B2` derivation `(a, b)`. -/
noncomputable def IsCProofStepA (A : Type) [L_arith.Structure A] (a b i : A) : Prop :=
  let s := betaA A a b i
  s = zeroA A ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA16A A a₀ d₀ h₀) ∨
  (∃ d₀ h₀ : A, leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA2A A d₀ h₀) ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA5'A A a₀ d₀ h₀) ∨
  (∃ a₀ d₀ h₀ u₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ leA A u₀ d₀ ∧
    s = cAxA7A A a₀ d₀ h₀ u₀) ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
    s = cAxGA A a₀ d₀ h₀) ∨
  (∃ j₁ j₂ : A, ltA A j₁ i ∧ ltA A j₂ i ∧ betaA A a b j₁ = cIA A (betaA A a b j₂) s) ∨
  (∃ j d₀ : A, ltA A j i ∧ leA A d₀ s ∧ s = cQA A d₀ (betaA A a b j))

/-- Bounded `C_NEQ + G_B2` proof certificate `CertC A n φ`: `n` encodes `(len, a, b)` proving `φ`.
-/
noncomputable def CertC (A : Type) [L_arith.Structure A] (n φ : A) : Prop :=
  let len := cFstA A n
  let a := cFstA A (cSndA A n)
  let b := cSndA A (cSndA A n)
  (∀ i : A, leA A i len → IsCProofStepA A a b i) ∧ betaA A a b len = φ

/-- Internal provability in `C_NEQ + G_B2` inside `A`: `∃ n, CertC A n φ`. -/
def CProofA (A : Type) [L_arith.Structure A] (φ : A) : Prop :=
  ∃ n : A, CertC A n φ

end CodedCalculusA

/-! ## 3. 3-Command Proof-Word Enumerator (`SHIFT`, `MP`, `AX`) and Proof Compilation in `A ⊨ PA` -/

section SwInvolutionPA

noncomputable def cISwA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A b a)) (ofNatA A 4)

noncomputable def cQSwA (A : Type) [L_arith.Structure A] (x a : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x a)) (ofNatA A 5)

noncomputable def cMSwA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A y x)) (ofNatA A 6)

noncomputable def cESwA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A y x)) (ofNatA A 7)

noncomputable def cAxA16SwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cQSwA A h (cISwA A (cISwA A (cQSwA A h a) (cFA A)) d))
    (cISwA A (cISwA A (cQSwA A h d) (cFA A)) a)

noncomputable def cAxA5'SwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cQSwA A d (cQSwA A a h)) (cQSwA A a (cQSwA A d h))

noncomputable def cAxA2SwA (A : Type) [L_arith.Structure A] (d h : A) : A :=
  cISwA A (cQSwA A h (cESwA A d h)) (cFA A)

noncomputable def cAxA7SwA (A : Type) [L_arith.Structure A] (a d h u : A) : A :=
  cISwA A (cISwA A (cISwA A a u) d) (cISwA A (cISwA A d a) (cISwA A h a))

noncomputable def cVMQSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cMSwA A d h) (cQSwA A a (cMSwA A d h))

noncomputable def cA34QSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cISwA A (cQSwA A a (cISwA A (cMSwA A a h) (cMSwA A a d)))
    (cISwA A (cQSwA A a (cISwA A (cMSwA A h a) (cMSwA A d a))) (cFA A))) (cESwA A d h)

noncomputable def cHBSwA (A : Type) [L_arith.Structure A] (a h : A) : A :=
  cQSwA A h (cISwA A a (cISwA A (cQSwA A h (cISwA A a (cMSwA A a h))) (cFA A)))

noncomputable def cSubQSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A a (cISwA A (cMSwA A h a) (cMSwA A d a))

noncomputable def cHSSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A d (cISwA A a (cISwA A (cQSwA A d (cISwA A (cSubQSwA A a d h) (cHBSwA A a h))) (cFA A)))

noncomputable def cHPSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A h (cISwA A (cHSSwA A a d h) (cMSwA A a h))

noncomputable def cCoreQSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A a (cISwA A (cHBSwA A a h) (cISwA A (cHPSwA A a d h) (cFA A)))

noncomputable def cAxGSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cISwA A (cVMQSwA A a d h) (cISwA A (cA34QSwA A a d h) (cCoreQSwA A a d h))) (cFA A)

/-- `β`-coded prefix table of `+4`-shifted `MUL4P4` `sw` on `{0, ..., x}` inside `A ⊨ PA`. -/
noncomputable def SwTableA (A : Type) [L_arith.Structure A] (x a b : A) : Prop :=
  ∀ m : A, leA A m x →
    (ltA A m (ofNatA A 4) → betaA A a b m = m) ∧
    (leA A (ofNatA A 4) m →
      betaA A a b m =
        addA A (addA A (mulA A (ofNatA A 4)
          (pairC A (betaA A a b (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                   (betaA A a b (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
          (ofNatA A 4))
          (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)))

section SwPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_not_lt_of_le {x y : A} (hle : leA A x y) (hlt : ltA A y x) : False :=
  pa_lt_irrefl hPA y (pa_lt_of_lt_of_le' hPA hlt hle)

private theorem pa_lt_or_ge (x y : A) : ltA A x y ∨ leA A y x := by
  rcases pa_le_total hPA x y with hxy | hyx
  · by_cases h : x = y
    · exact Or.inr (h ▸ pa_le_refl hPA x)
    · exact Or.inl ((pa_lt_iff_le_and_ne hPA).mpr ⟨hxy, h⟩)
  · exact Or.inr hyx

private theorem pa_four_ne_zero : (ofNatA A 4 : A) ≠ zeroA A := by
  intro h
  exact absurd (pa_ofNat_inj hPA (h.trans (pa_ofNat_zero (A := A)).symm)) (by decide)

private theorem pa_div4_sub4_lt_of_ge4 {m : A} (hm : leA A (ofNatA A 4) m) :
    ltA A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4)) m := by
  set m' := subA A m (ofNatA A 4)
  have hsub_lt : ltA A m' m := pa_sub_lt_self hPA hm ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  have hdm := pa_div_add_mod hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)
  have hq_le : leA A (divA A m' (ofNatA A 4)) m' := by
    have h1 := pa_le_trans hPA
      (pa_le_mul_self_left hPA (ofNatA A 4) (divA A m' (ofNatA A 4)) ((pa_ofNat_lt_iff hPA).mpr
        (by decide : 0 < 4)))
      (pa_le_add_self_right _ (modA A m' (ofNatA A 4)))
    rwa [← hdm] at h1
  exact pa_lt_of_le_of_lt' hPA hq_le hsub_lt

private theorem pa_sub4_add4 (p r : A) :
    subA A (addA A (addA A p (ofNatA A 4)) r) (ofNatA A 4) = addA A p r :=
  pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA (ofNatA A 4), pa_add_assoc hPA, pa_add_comm hPA r (ofNatA A 4),
      ← pa_add_assoc hPA])

private theorem pa_definable1_swTable_packed :
    Definable1 A (fun u => SwTableA A (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u))) := by
  let fx : A → A := cFstA A
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfx : DefinableFun1 A fx := pa_definableFun1_cFst hPA
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have h_sub2 : DefinableFun2 A (subA A) := pa_definableFun2_sub hPA
  have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
  have h_div2 : DefinableFun2 A (divA A) := pa_definableFun2_div hPA
  have h_beta_of : ∀ {g : A → A → A}, DefinableFun2 A g →
      DefinableFun2 A (fun u m => betaA A (fa u) (fb u) (g u m)) := by
    intro g hg
    have heq : (fun u m => betaA A (fa u) (fb u) (g u m)) =
        (fun u m => modA A (fa u) (addA A (ofNatA A 1) (mulA A (addA A (ofNatA A 1) (g u m))
          (fb u)))) := by
      funext u m; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1)) hg)
          (DefinableFun2.comp_left hfb)))
  have h_m4 : DefinableFun1 A (fun m => subA A m (ofNatA A 4)) :=
    DefinableFun1.app2 h_sub2 DefinableFun1.id (DefinableFun1.const (ofNatA A 4))
  have h_q1 : DefinableFun1 A (fun m => divA A (subA A m (ofNatA A 4)) (ofNatA A 4)) :=
    DefinableFun1.app2 h_div2 h_m4 (DefinableFun1.const (ofNatA A 4))
  have h_r : DefinableFun2 A (fun _ m => modA A (subA A m (ofNatA A 4)) (ofNatA A 4)) :=
    DefinableFun2.comp_right (DefinableFun1.app2 h_mod2 h_m4 (DefinableFun1.const (ofNatA A 4)))
  have h_sndq : DefinableFun2 A (fun _ m => sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) :=
    DefinableFun2.comp_right ((pa_definableFun1_sndC hPA).comp h_q1)
  have h_fstq : DefinableFun2 A (fun _ m => fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) :=
    DefinableFun2.comp_right ((pa_definableFun1_fstC hPA).comp h_q1)
  have h_bm : DefinableFun2 A (fun u m => betaA A (fa u) (fb u) m) :=
    h_beta_of DefinableFun2.snd
  have h_bs := h_beta_of h_sndq
  have h_bf := h_beta_of h_fstq
  have h_rhs : DefinableFun2 A (fun u m =>
      addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (betaA A (fa u) (fb u) (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                 (betaA A (fa u) (fb u) (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A m (ofNatA A 4)) (ofNatA A 4))) :=
    DefinableFun2.app2 DefinableFun2.add
      (DefinableFun2.app2 DefinableFun2.add
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 4))
          (DefinableFun2.app2 (pa_definableFun2_pairC hPA) h_bs h_bf))
        (DefinableFun2.const (ofNatA A 4)))
      h_r
  have h_lt4 : Definable2 A (fun _ m => ltA A m (ofNatA A 4)) :=
    Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.const (ofNatA A 4))
  have h_ge4 : Definable2 A (fun _ m => leA A (ofNatA A 4) m) :=
    Definable2.app2 Definable2.le (DefinableFun2.const (ofNatA A 4)) DefinableFun2.snd
  have h_le : Definable2 A (fun u m => leA A m (fx u)) :=
    Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.comp_left hfx)
  exact Definable1.all (h_le.imp
    ((h_lt4.imp (Definable2.eq_fun2 h_bm DefinableFun2.snd)).and
     (h_ge4.imp (Definable2.eq_fun2 h_bm h_rhs))))

theorem pa_swTable_exists (x : A) : ∃ a b : A, SwTableA A x a b := by
  have hP : Definable1 A (fun n => ∃ a b : A, SwTableA A n a b) :=
    Definable1.ex_pair hPA (R := fun n a b => SwTableA A n a b) (pa_definable1_swTable_packed hPA)
  refine pa_induction hPA hP ?_ ?_ x
  · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A) with ⟨a, b, _, h0⟩
    refine ⟨a, b, fun m hm => ?_⟩
    have hm0 : m = zeroA A := pa_le_antisymm hPA hm (pa_zero_le hPA m)
    subst hm0
    refine ⟨fun _ => h0, fun hge => ?_⟩
    exact False.elim (pa_not_lt_of_le hPA hge ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4)))
  · rintro n ⟨a, b, htab⟩
    let _ := Classical.propDecidable (ltA A (succA A n) (ofNatA A 4))
    let val : A :=
      if ltA A (succA A n) (ofNatA A 4) then succA A n
      else addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (betaA A a b (sndC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))))
                 (betaA A a b (fstC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))
    rcases pa_beta_extend hPA a b (succA A n) val with ⟨a', b', hagree, hs⟩
    refine ⟨a', b', fun m hm => ?_⟩
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hm with hmn | rfl
    · have hmlt : ltA A m (succA A n) := by
        rcases hmn with ⟨d, hd⟩
        exact ⟨d, by rw [(basicLaws_of_model hPA).add_succ, hd]⟩
      have hm_tab := htab m hmn
      refine ⟨fun hlt4 => by rw [hagree m hmlt, hm_tab.1 hlt4], fun hge4 => ?_⟩
      have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
      have hs_lt : ltA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) (pa_lt_trans hPA hqlt hmlt)
      have hf_lt : ltA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) (pa_lt_trans hPA hqlt hmlt)
      rw [hagree m hmlt, hagree _ hs_lt, hagree _ hf_lt]
      exact hm_tab.2 hge4
    · refine ⟨fun hlt4 => by rw [hs]; simp [val, hlt4], fun hge4 => ?_⟩
      have hnotlt : ¬ ltA A (succA A n) (ofNatA A 4) := pa_not_lt_of_le hPA hge4
      have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
      have hs_lt :
        ltA A (sndC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) hqlt
      have hf_lt :
        ltA A (fstC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) hqlt
      rw [hs, hagree _ hs_lt, hagree _ hf_lt]
      simp [val, hnotlt]

theorem pa_swTable_uniq {x₁ a₁ b₁ x₂ a₂ b₂ : A}
    (h1 : SwTableA A x₁ a₁ b₁) (h2 : SwTableA A x₂ a₂ b₂) :
    ∀ m : A, leA A m x₁ → leA A m x₂ → betaA A a₁ b₁ m = betaA A a₂ b₂ m := by
  have hP : Definable1 A (fun m => leA A m x₁ → leA A m x₂ → betaA A a₁ b₁ m = betaA A a₂ b₂ m) :=
    (Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const x₁)).imp
      ((Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const x₂)).imp
        (Definable1.eq_funs
          (pa_definableFun1_beta hPA (DefinableFun1.const a₁)
            (DefinableFun1.const b₁) DefinableFun1.id)
          (pa_definableFun1_beta hPA (DefinableFun1.const a₂)
            (DefinableFun1.const b₂) DefinableFun1.id)))
  refine pa_strong_induction hPA hP ?_
  intro m ih hm1 hm2
  rcases pa_lt_or_ge hPA m (ofNatA A 4) with hlt4 | hge4
  · rw [(h1 m hm1).1 hlt4, (h2 m hm2).1 hlt4]
  · rw [(h1 m hm1).2 hge4, (h2 m hm2).2 hge4]
    have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
    have hs_lt : ltA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) hqlt
    have hf_lt : ltA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) hqlt
    have hs_le : leA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      ((pa_lt_iff_le_and_ne hPA).mp hs_lt).1
    have hf_le : leA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      ((pa_lt_iff_le_and_ne hPA).mp hf_lt).1
    rw [ih _ hs_lt (pa_le_trans hPA hs_le hm1) (pa_le_trans hPA hs_le hm2),
        ih _ hf_lt (pa_le_trans hPA hf_le hm1) (pa_le_trans hPA hf_le hm2)]

/-- `PA`-internal self-inverse `+4`-shifted `MUL4P4` involution `swA : A → A`. -/
noncomputable def swA (A : Type) [L_arith.Structure A] (hPA : A ⊨ PA) (x : A) : A :=
  let a := Classical.choose (pa_swTable_exists hPA x)
  let b := Classical.choose (Classical.choose_spec (pa_swTable_exists hPA x))
  betaA A a b x

theorem pa_swA_eq_of_table {x a b m : A} (ht : SwTableA A x a b) (hm : leA A m x) :
    swA A hPA m = betaA A a b m := by
  unfold swA
  have ht_m := Classical.choose_spec (Classical.choose_spec (pa_swTable_exists hPA m))
  exact pa_swTable_uniq hPA ht_m ht m (pa_le_refl hPA m) hm

theorem pa_swA_eq_iff (x y : A) :
    swA A hPA x = y ↔ ∃ a b : A, SwTableA A x a b ∧ betaA A a b x = y := by
  constructor
  · intro h
    rcases pa_swTable_exists hPA x with ⟨a, b, ht⟩
    exact ⟨a, b, ht, (pa_swA_eq_of_table hPA ht (pa_le_refl hPA x)).symm.trans h⟩
  · rintro ⟨a, b, ht, hb⟩
    exact (pa_swA_eq_of_table hPA ht (pa_le_refl hPA x)).trans hb

theorem pa_definableFun1_swA : DefinableFun1 A (swA A hPA) := by
  refine Definable2.equiv (fun x y => pa_swA_eq_iff hPA x y) ?_
  refine Definable2.of_pair hPA ?_
  let fx : A → A := fun u => cFstA A (cFstA A u)
  let fy : A → A := fun u => cSndA A (cFstA A u)
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfx : DefinableFun1 A fx := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cFst hPA)
  have hfy : DefinableFun1 A fy := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cFst hPA)
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have htab : Definable1 A (fun u => SwTableA A (fx u) (fa u) (fb u)) := by
    have hcomp := (pa_definable1_swTable_packed hPA).comp_fun
      (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hfx
        (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hfa hfb))
    refine Definable1.equiv (fun u => ?_) hcomp
    simp [cFstA, cSndA, pa_cUnpair_cPair hPA]
  have heq : Definable1 A (fun u => betaA A (fa u) (fb u) (fx u) = fy u) :=
    Definable1.eq_funs (pa_definableFun1_beta hPA hfa hfb hfx) hfy
  exact Definable1.ex_pair hPA
    (R := fun p a b => SwTableA A (cFstA A p) a b ∧ betaA A a b (cFstA A p) = cSndA A p)
    (htab.and heq)

theorem pa_swA_lt4 {m : A} (hm : ltA A m (ofNatA A 4)) : swA A hPA m = m := by
  rcases pa_swTable_exists hPA m with ⟨a, b, ht⟩
  rw [pa_swA_eq_of_table hPA ht (pa_le_refl hPA m), (ht m (pa_le_refl hPA m)).1 hm]

theorem pa_swA_ge4 {m : A} (hm : leA A (ofNatA A 4) m) :
    swA A hPA m =
      addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (swA A hPA (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                 (swA A hPA (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)) := by
  rcases pa_swTable_exists hPA m with ⟨a, b, ht⟩
  have hqlt := pa_div4_sub4_lt_of_ge4 hPA hm
  have hs_le : leA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
    ((pa_lt_iff_le_and_ne hPA).mp (pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) hqlt)).1
  have hf_le : leA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
    ((pa_lt_iff_le_and_ne hPA).mp (pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) hqlt)).1
  rw [pa_swA_eq_of_table hPA ht (pa_le_refl hPA m),
      pa_swA_eq_of_table hPA ht hs_le,
      pa_swA_eq_of_table hPA ht hf_le]
  exact (ht m (pa_le_refl hPA m)).2 hm

theorem pa_swA_zero : swA A hPA (zeroA A) = zeroA A :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))

theorem pa_swA_one : swA A hPA (ofNatA A 1) = ofNatA A 1 :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))

theorem pa_swA_two : swA A hPA (ofNatA A 2) = ofNatA A 2 :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 2 < 4))

private theorem pa_div_mod_four_pair (q r : A) (hr : ltA A r (ofNatA A 4)) :
    divA A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) = q ∧
    modA A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) = r := by
  have hspec : divModSpec A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) q r :=
    Or.inr ⟨pa_four_ne_zero hPA, rfl, hr⟩
  exact pa_divMod_of_spec hPA hspec

theorem pa_swA_invol : ∀ n : A, swA A hPA (swA A hPA n) = n := by
  have hP : Definable1 A (fun n => swA A hPA (swA A hPA n) = n) :=
    Definable1.eq_funs ((pa_definableFun1_swA hPA).comp (pa_definableFun1_swA hPA)) DefinableFun1.id
  refine pa_strong_induction hPA hP ?_
  intro n ih
  rcases pa_lt_or_ge hPA n (ofNatA A 4) with hlt4 | hge4
  · rw [pa_swA_lt4 hPA hlt4, pa_swA_lt4 hPA hlt4]
  · rw [pa_swA_ge4 hPA hge4]
    set m' := subA A n (ofNatA A 4)
    set q := divA A m' (ofNatA A 4)
    set r := modA A m' (ofNatA A 4)
    have hr : ltA A r (ofNatA A 4) := pa_mod_lt hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)
    have hqlt : ltA A q n := pa_div4_sub4_lt_of_ge4 hPA hge4
    have hge4' : leA A (ofNatA A 4)
        (addA A (addA A (mulA A (ofNatA A 4) (pairC A (swA A hPA (sndC A q)) (swA A hPA
          (fstC A q)))) (ofNatA A 4)) r) :=
      pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ r)
    rw [pa_swA_ge4 hPA hge4', pa_sub4_add4 hPA]
    have hdm :=
      pa_div_mod_four_pair hPA (pairC A (swA A hPA (sndC A q)) (swA A hPA (fstC A q))) r hr
    rw [hdm.1, hdm.2, pa_sndC_pairC hPA, pa_fstC_pairC hPA]
    rw [ih (fstC A q) (pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA q) hqlt),
        ih (sndC A q) (pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA q) hqlt),
        pa_pairC_unpairC hPA q]
    have h4m' : addA A (ofNatA A 4) m' = n := by
      rcases hge4 with ⟨d, hd⟩
      have hm' : m' = d := pa_sub_eq_of_add_eq hPA hd
      rw [hm', hd]
    have hqrm : addA A (mulA A (ofNatA A 4) q) r = m' :=
      (pa_div_add_mod hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)).symm
    calc addA A (addA A (mulA A (ofNatA A 4) q) (ofNatA A 4)) r
        = addA A (addA A (ofNatA A 4) (mulA A (ofNatA A 4) q)) r := by
          rw [pa_add_comm hPA (mulA A (ofNatA A 4) q) (ofNatA A 4)]
      _ = addA A (ofNatA A 4) (addA A (mulA A (ofNatA A 4) q) r) := pa_add_assoc hPA _ _ _
      _ = addA A (ofNatA A 4) m' := by rw [hqrm]
      _ = n := h4m'

theorem pa_swA_inj {x y : A} (h : swA A hPA x = swA A hPA y) : x = y := by
  have h1 := congrArg (swA A hPA) h
  rwa [pa_swA_invol hPA, pa_swA_invol hPA] at h1

private theorem pa_swA_tag (x y t : A) (ht : ltA A t (ofNatA A 4)) :
    swA A hPA (addA A (addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 4)) t) =
      addA A (addA A (mulA A (ofNatA A 4) (pairC A (swA A hPA y) (swA A hPA x))) (ofNatA A 4)) t :=
        by
  have hge4 :
    leA A (ofNatA A 4) (addA A (addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 4)) t) :=
    pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ t)
  rw [pa_swA_ge4 hPA hge4, pa_sub4_add4 hPA]
  have hdm := pa_div_mod_four_pair hPA (pairC A x y) t ht
  rw [hdm.1, hdm.2, pa_sndC_pairC hPA, pa_fstC_pairC hPA]

theorem pa_swA_cIA (a b : A) : swA A hPA (cIA A a b) = cISwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  simpa only [cIA, cISwA, (basicLaws_of_model hPA).add_zero] using h

theorem pa_swA_cQA (x a : A) : swA A hPA (cQA A x a) = cQSwA A (swA A hPA x) (swA A hPA a) := by
  have h := pa_swA_tag hPA a x (ofNatA A 1) ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))
  simpa only [cQA, cQSwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cMA (a b : A) : swA A hPA (cMA A a b) = cMSwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (ofNatA A 2) ((pa_ofNat_lt_iff hPA).mpr (by decide : 2 < 4))
  simpa only [cMA, cMSwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cEA (a b : A) : swA A hPA (cEA A a b) = cESwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (ofNatA A 3) ((pa_ofNat_lt_iff hPA).mpr (by decide : 3 < 4))
  simpa only [cEA, cESwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cAxA16A (a d h : A) :
    swA A hPA (cAxA16A A a d h) = cAxA16SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA16A, cAxA16SwA, cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_two hPA]

theorem pa_swA_cAxA2A (d h : A) :
    swA A hPA (cAxA2A A d h) = cAxA2SwA A (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA2A, cAxA2SwA, cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_cEA hPA, pa_swA_two hPA]

theorem pa_swA_cAxA5'A (a d h : A) :
    swA A hPA (cAxA5'A A a d h) = cAxA5'SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA5'A, cAxA5'SwA, pa_swA_cIA hPA, pa_swA_cQA hPA]

theorem pa_swA_cAxA7A (a d h u : A) :
    swA A hPA (cAxA7A A a d h u) =
      cAxA7SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u) := by
  simp only [cAxA7A, cAxA7SwA, pa_swA_cIA hPA]

theorem pa_swA_cAxGA (a d h : A) :
    swA A hPA (cAxGA A a d h) = cAxGSwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxGA, cAxGSwA, cVMQA, cVMQSwA, cA34QA, cA34QSwA, cCoreQA, cCoreQSwA,
    cHPA, cHPSwA, cHSA, cHSSwA, cSubQA, cSubQSwA, cHBA, cHBSwA,
    cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_cMA hPA, pa_swA_cEA hPA, pa_swA_two hPA]

end SwPA

end SwInvolutionPA

section SwExtraPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_cISwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cISwA A (f x) (g x)) := by
  unfold cISwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hg hf))
    (DefinableFun1.const (ofNatA A 4))

theorem pa_definableFun1_cQSwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cQSwA A (f x) (g x)) := by
  unfold cQSwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hf hg))
    (DefinableFun1.const (ofNatA A 5))

theorem pa_definableFun1_cMSwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cMSwA A (f x) (g x)) := by
  unfold cMSwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hg hf))
    (DefinableFun1.const (ofNatA A 6))

theorem pa_definableFun1_cESwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cESwA A (f x) (g x)) := by
  unfold cESwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hg hf))
    (DefinableFun1.const (ofNatA A 7))

theorem pa_definableFun1_cAxA16Sw {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA16SwA A (fa x) (fd x) (fh x)) := by
  have hcF : DefinableFun1 A (fun _ => cFA A) := DefinableFun1.const (cFA A)
  exact pa_definableFun1_cISwA hPA
    (pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA
      (pa_definableFun1_cQSwA hPA hfh hfa) hcF) hfd))
    (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfh hfd)
      hcF) hfa)

theorem pa_definableFun1_cAxA2Sw {fd fh : A → A}
    (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA2SwA A (fd x) (fh x)) :=
  pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cESwA hPA hfd hfh))
    (DefinableFun1.const (cFA A))

theorem pa_definableFun1_cAxA5'Sw {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA5'SwA A (fa x) (fd x) (fh x)) :=
  pa_definableFun1_cISwA hPA
    (pa_definableFun1_cQSwA hPA hfd (pa_definableFun1_cQSwA hPA hfa hfh))
    (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cQSwA hPA hfd hfh))

theorem pa_definableFun1_cAxA7Sw {fa fd fh fu : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd)
    (hfh : DefinableFun1 A fh) (hfu : DefinableFun1 A fu) :
    DefinableFun1 A (fun x => cAxA7SwA A (fa x) (fd x) (fh x) (fu x)) :=
  pa_definableFun1_cISwA hPA
    (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA hfa hfu) hfd)
    (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA hfd hfa)
      (pa_definableFun1_cISwA hPA hfh hfa))

theorem pa_definableFun1_cAxGSw {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxGSwA A (fa x) (fd x) (fh x)) := by
  have hcF : DefinableFun1 A (fun _ => cFA A) := DefinableFun1.const (cFA A)
  have hvm := pa_definableFun1_cISwA hPA (pa_definableFun1_cMSwA hPA hfd hfh)
    (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cMSwA hPA hfd hfh))
  have ha34 := pa_definableFun1_cISwA hPA
    (pa_definableFun1_cISwA hPA
      (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA
        (pa_definableFun1_cMSwA hPA hfa hfh) (pa_definableFun1_cMSwA hPA hfa hfd)))
      (pa_definableFun1_cISwA hPA
        (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA
          (pa_definableFun1_cMSwA hPA hfh hfa) (pa_definableFun1_cMSwA hPA hfd hfa))) hcF))
    (pa_definableFun1_cESwA hPA hfd hfh)
  have hhb := pa_definableFun1_cQSwA hPA hfh
    (pa_definableFun1_cISwA hPA hfa
      (pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cISwA hPA hfa
        (pa_definableFun1_cMSwA hPA hfa hfh))) hcF))
  have hsub :=
    pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA (pa_definableFun1_cMSwA hPA hfh hfa)
    (pa_definableFun1_cMSwA hPA hfd hfa))
  have hhs := pa_definableFun1_cQSwA hPA hfd
    (pa_definableFun1_cISwA hPA hfa (pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfd
      (pa_definableFun1_cISwA hPA hsub hhb)) hcF))
  have hhp :=
    pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cISwA hPA hhs
    (pa_definableFun1_cMSwA hPA hfa hfh))
  have hcore :=
    pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA hhb
    (pa_definableFun1_cISwA hPA hhp hcF))
  exact pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA hvm
    (pa_definableFun1_cISwA hPA ha34 hcore)) hcF

theorem pa_left_le_cISw (a b : A) : leA A a (cISwA A a b) :=
  pa_le_trans hPA (pa_right_le_pairC hPA b a)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cISw (a b : A) : leA A b (cISwA A a b) :=
  pa_le_trans hPA (pa_left_le_pairC hPA b a)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

end SwExtraPA

section EnumeratorArith

/-- 4-register memory of the 3-command enumerator `(t, w, d, h)` over `A`. -/
structure CMemA (A : Type) where
  t : A
  w : A
  d : A
  h : A

/-- Full 6-register enumerator store `(np, pl, t, w, d, h)` over `A`. -/
structure CStoreA (A : Type) where
  np : A
  pl : A
  mem : CMemA A

/-- Initial enumerator store `(np = 2, pl = 0, mem = 0)` over `A`. -/
noncomputable def cInitStoreA (A : Type) [L_arith.Structure A] : CStoreA A :=
  ⟨ofNatA A 2, zeroA A, ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩⟩

/-- Encode `CMemA A` into `A` using nested `cPairA`. -/
noncomputable def encodeCMemA (A : Type) [L_arith.Structure A] (m : CMemA A) : A :=
  cPairA A m.t (cPairA A m.w (cPairA A m.d m.h))

noncomputable def decodeCMemA (A : Type) [L_arith.Structure A] (z : A) : CMemA A :=
  ⟨cFstA A z, cFstA A (cSndA A z), cFstA A (cSndA A (cSndA A z)), cSndA A (cSndA A (cSndA A z))⟩

/-- Encode `CStoreA A` into `A` using nested `cPairA`. -/
noncomputable def encodeCStoreA (A : Type) [L_arith.Structure A] (st : CStoreA A) : A :=
  cPairA A st.np (cPairA A st.pl (encodeCMemA A st.mem))

noncomputable def decodeCStoreA (A : Type) [L_arith.Structure A] (z : A) : CStoreA A :=
  ⟨cFstA A z, cFstA A (cSndA A z), decodeCMemA A (cSndA A (cSndA A z))⟩

section StoreEncodingPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_decodeCMemA_encode (m : CMemA A) : decodeCMemA A (encodeCMemA A m) = m := by
  cases m
  simp only [decodeCMemA, encodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA]

theorem pa_encodeCMemA_decode (z : A) : encodeCMemA A (decodeCMemA A z) = z := by
  simp only [encodeCMemA, decodeCMemA, pa_cPair_cUnpair hPA]

theorem pa_decodeCStoreA_encode (st : CStoreA A) : decodeCStoreA A (encodeCStoreA A st) = st := by
  cases st
  simp only [decodeCStoreA, encodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
    pa_decodeCMemA_encode hPA]

theorem pa_encodeCStoreA_decode (z : A) : encodeCStoreA A (decodeCStoreA A z) = z := by
  simp only [encodeCStoreA, decodeCStoreA, pa_encodeCMemA_decode hPA, pa_cPair_cUnpair hPA]

end StoreEncodingPA

/-- Proof-word commands over `A`. -/
inductive CCmdA (A : Type)
  | shift : CCmdA A
  | mp (x : A) : CCmdA A
  | ax (a x y : A) : CCmdA A

open Classical in
noncomputable def cDecodeStepA (A : Type) [L_arith.Structure A] (code : A) : CCmdA A × A :=
  let tag := fstC A code
  let rest := sndC A code
  if tag = zeroA A then (.shift, rest)
  else if tag = ofNatA A 1 then (.mp (fstC A rest), sndC A rest)
  else
    let a := subA A tag (ofNatA A 2)
    let y := fstC A rest
    let p2 := sndC A rest
    (.ax a (fstC A p2) y, sndC A p2)

open Classical in
noncomputable def cStepCmdA (A : Type) [L_arith.Structure A] (cmd : CCmdA A) (m : CMemA A) :
    Option (CMemA A) :=
  match cmd with
  | .shift =>
    if addA A m.t m.h = ofNatA A 1 then none
    else some ⟨m.h, sndC A m.w, m.d, fstC A m.w⟩
  | .mp x =>
    let v := addA A m.d x
    if m.h = cISwA A m.t v then some ⟨v, pairC A (zeroA A) m.w, v, zeroA A⟩
    else some ⟨zeroA A, m.w, v, zeroA A⟩
  | .ax a x y =>
    let u := m.d
    let d2 := addA A m.d x
    let h2 := addA A m.h y
    let w0 := pairC A m.t m.w
    let w1 := pairC A (cQSwA A m.d m.h) w0
    let w2 := pairC A (cAxA7SwA A a d2 h2 u) w1
    let w3 := pairC A (cAxA2SwA A d2 h2) w2
    let w4 := pairC A (cAxA5'SwA A a d2 h2) w3
    let w5 := pairC A (cAxA16SwA A a d2 h2) w4
    let t' := if a ≠ d2 ∧ a ≠ h2 then cAxGSwA A a d2 h2 else zeroA A
    some ⟨t', w5, zeroA A, zeroA A⟩

open Classical in
noncomputable def cStepPlA (A : Type) [L_arith.Structure A] (code : A) (m : CMemA A) :
    Option (A × CMemA A) :=
  let dc := cDecodeStepA A code
  match dc.1 with
  | .ax a x y =>
    match cStepCmdA A (.ax a x y) m with
    | none => none
    | some mem' =>
      if a = addA A m.d x then
        some (sndC A dc.2, ⟨zeroA A, mem'.w, fstC A dc.2, zeroA A⟩)
      else
        some (dc.2, mem')
  | cmd =>
    match cStepCmdA A cmd m with
    | none => none
    | some mem' => some (dc.2, mem')

open Classical in
noncomputable def cEnumStepA (A : Type) [L_arith.Structure A] (st : CStoreA A) :
    Option (CStoreA A) :=
  let np' := if st.pl = zeroA A then succA A st.np else st.np
  let code := if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1)
  match cStepPlA A code st.mem with
  | none => none
  | some (pl', mem') => some ⟨np', pl', mem'⟩

/-- Word constructors matching `CGB2Calc` proof-word / tail encodings. -/
noncomputable def cWordShiftA (A : Type) [L_arith.Structure A] (tail : A) : A :=
  pairC A (zeroA A) tail

noncomputable def cWordMpA (A : Type) [L_arith.Structure A] (x tail : A) : A :=
  pairC A (ofNatA A 1) (pairC A x tail)

noncomputable def cWordAxA (A : Type) [L_arith.Structure A] (a x y tail : A) : A :=
  pairC A (addA A a (ofNatA A 2)) (pairC A y (pairC A x tail))

section EnumStepPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_cDecodeStepA_snd_le (code : A) : leA A (cDecodeStepA A code).2 code := by
  unfold cDecodeStepA
  dsimp only
  split_ifs
  · exact pa_sndC_le hPA code
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_sndC_le hPA code)
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_le_trans hPA (pa_sndC_le hPA _)
      (pa_sndC_le hPA code))

theorem pa_cStepPlA_snd_le {code pl' : A} {m m' : CMemA A}
    (h : cStepPlA A code m = some (pl', m')) : leA A pl' code := by
  unfold cStepPlA at h
  dsimp only at h
  cases hd : (cDecodeStepA A code).1 with
  | shift =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A .shift m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact pa_cDecodeStepA_snd_le hPA code
  | mp x =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A (.mp x) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact pa_cDecodeStepA_snd_le hPA code
  | ax a x y =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A (.ax a x y) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h
      by_cases had : a = addA A m.d x
      · rw [ite_eq_left had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_cDecodeStepA_snd_le hPA code)
      · rw [ite_eq_right had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact pa_cDecodeStepA_snd_le hPA code

omit hPA in
theorem pa_cStepPlA_none_iff (code : A) (m : CMemA A) :
    (cStepPlA A code m = none) ↔ (fstC A code = zeroA A ∧ addA A m.t m.h = ofNatA A 1) := by
  unfold cStepPlA cDecodeStepA cStepCmdA
  by_cases ht0 : fstC A code = zeroA A
  · rw [ite_eq_left ht0]; dsimp only
    by_cases hsum : addA A m.t m.h = ofNatA A 1
    · simp [ht0, hsum]
    · simp [ht0, hsum]
  · by_cases ht1 : fstC A code = ofNatA A 1
    · rw [ite_eq_right ht0, ite_eq_left ht1]; dsimp only
      split_ifs <;> simp [ht0]
    · rw [ite_eq_right ht0, ite_eq_right ht1]; dsimp only
      split_ifs <;> simp [ht0]

theorem pa_cDecodeStepA_wordShift (tail : A) :
    cDecodeStepA A (cWordShiftA A tail) = (.shift, tail) := by
  unfold cDecodeStepA cWordShiftA
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem pa_cDecodeStepA_wordMp (x tail : A) :
    cDecodeStepA A (cWordMpA A x tail) = (.mp x, tail) := by
  unfold cDecodeStepA cWordMpA
  have h10 : ofNatA A 1 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA, h10]

theorem pa_cDecodeStepA_wordAx (a x y tail : A) :
    cDecodeStepA A (cWordAxA A a x y tail) = (.ax a x y, tail) := by
  unfold cDecodeStepA cWordAxA
  have hne0 : addA A a (ofNatA A 2) ≠ zeroA A := fun h => by
    have := (pa_add_eq_zero_iff hPA).mp h
    exact (basicLaws_of_model hPA).succ_ne_zero _ this.2
  have hne1 : addA A a (ofNatA A 2) ≠ ofNatA A 1 := fun h => by
    have hge : leA A (ofNatA A 2) (addA A a (ofNatA A 2)) := pa_le_add_self_left hPA a _
    rw [h] at hge
    exact absurd ((pa_ofNat_le_iff hPA).mp hge) (by decide)
  have hsub : subA A (addA A a (ofNatA A 2)) (ofNatA A 2) = a :=
    pa_sub_eq_of_add_eq hPA (pa_add_comm hPA (ofNatA A 2) a)
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA, hne0, hne1, hsub]

private theorem pa_definableFun1_fstC_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => fstC A (f x)) :=
  (pa_definableFun1_fstC hPA).comp hf

private theorem pa_definableFun1_sndC_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => sndC A (f x)) :=
  (pa_definableFun1_sndC hPA).comp hf

private theorem pa_definableFun1_pairC_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => pairC A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_pairC hPA) hf hg

private theorem pa_definableFun1_cFstA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cFstA A (f x)) :=
  (pa_definableFun1_cFst hPA).comp hf

private theorem pa_definableFun1_cSndA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cSndA A (f x)) :=
  (pa_definableFun1_cSnd hPA).comp hf

private theorem pa_definableFun1_sub_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => subA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_sub hPA) hf hg

omit hPA in
private theorem pa_definableFun1_add_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => addA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

private theorem pa_definable_stepPlRel {fc fpl' fmt fmw fmd fmh fmt' fmw' fmd' fmh' : A → A}
    (hfc : DefinableFun1 A fc) (hfpl' : DefinableFun1 A fpl')
    (hfmt : DefinableFun1 A fmt) (hfmw : DefinableFun1 A fmw)
    (hfmd : DefinableFun1 A fmd) (hfmh : DefinableFun1 A fmh)
    (hfmt' : DefinableFun1 A fmt') (hfmw' : DefinableFun1 A fmw')
    (hfmd' : DefinableFun1 A fmd') (hfmh' : DefinableFun1 A fmh') :
    Definable1 A (fun z =>
      cStepPlA A (fc z) ⟨fmt z, fmw z, fmd z, fmh z⟩ =
        some (fpl' z, ⟨fmt' z, fmw' z, fmd' z, fmh' z⟩)) := by
  have htag := pa_definableFun1_fstC_f hPA hfc
  have hrest := pa_definableFun1_sndC_f hPA hfc
  have h0 : Definable1 A (fun z => fstC A (fc z) = zeroA A ∧
      addA A (fmt z) (fmh z) ≠ ofNatA A 1 ∧
      fpl' z = sndC A (fc z) ∧
      fmt' z = fmh z ∧ fmw' z = sndC A (fmw z) ∧ fmd' z = fmd z ∧ fmh' z = fstC A (fmw z)) :=
    (Definable1.eq_const_right (c := zeroA A) htag).and
      ((Definable1.eq_const_right (c := ofNatA A 1) (pa_definableFun1_add_f hfmt hfmh)).not.and
        ((Definable1.eq_funs hfpl' hrest).and
          ((Definable1.eq_funs hfmt' hfmh).and
            ((Definable1.eq_funs hfmw' (pa_definableFun1_sndC_f hPA hfmw)).and
              ((Definable1.eq_funs hfmd' hfmd).and
                (Definable1.eq_funs hfmh' (pa_definableFun1_fstC_f hPA hfmw)))))))
  have hv := pa_definableFun1_add_f hfmd (pa_definableFun1_fstC_f hPA hrest)
  have hiv := pa_definableFun1_cISwA hPA hfmt hv
  have hrest1 := pa_definableFun1_sndC_f hPA hrest
  have h1 : Definable1 A (fun z => fstC A (fc z) = ofNatA A 1 ∧
      fpl' z = sndC A (sndC A (fc z)) ∧
      ((fmh z = cISwA A (fmt z) (addA A (fmd z) (fstC A (sndC A (fc z)))) ∧
        fmt' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧
        fmw' z = pairC A (zeroA A) (fmw z) ∧
        fmd' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧ fmh' z = zeroA A) ∨
       (fmh z ≠ cISwA A (fmt z) (addA A (fmd z) (fstC A (sndC A (fc z)))) ∧
        fmt' z = zeroA A ∧ fmw' z = fmw z ∧
        fmd' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧ fmh' z = zeroA A))) :=
    (Definable1.eq_const_right (c := ofNatA A 1) htag).and
      ((Definable1.eq_funs hfpl' hrest1).and
        (((Definable1.eq_funs hfmh hiv).and
          ((Definable1.eq_funs hfmt' hv).and
            ((Definable1.eq_funs hfmw' (pa_definableFun1_pairC_f hPA (DefinableFun1.const
              (zeroA A)) hfmw)).and
              ((Definable1.eq_funs hfmd' hv).and (Definable1.eq_const_right
                (c := zeroA A) hfmh'))))).or
         ((Definable1.eq_funs hfmh hiv).not.and
          ((Definable1.eq_const_right (c := zeroA A) hfmt').and
            ((Definable1.eq_funs hfmw' hfmw).and
              ((Definable1.eq_funs hfmd' hv).and (Definable1.eq_const_right
                (c := zeroA A) hfmh')))))))
  have ha := pa_definableFun1_sub_f hPA htag (DefinableFun1.const (ofNatA A 2))
  have hy := pa_definableFun1_fstC_f hPA hrest
  have hx := pa_definableFun1_fstC_f hPA hrest1
  have hrest2 := pa_definableFun1_sndC_f hPA hrest1
  have hd2 := pa_definableFun1_add_f hfmd hx
  have hh2 := pa_definableFun1_add_f hfmh hy
  have hw0 := pa_definableFun1_pairC_f hPA hfmt hfmw
  have hw1 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cQSwA hPA hfmd hfmh) hw0
  have hw2 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA7Sw hPA ha hd2 hh2 hfmd) hw1
  have hw3 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA2Sw hPA hd2 hh2) hw2
  have hw4 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA5'Sw hPA ha hd2 hh2) hw3
  have hw5 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA16Sw hPA ha hd2 hh2) hw4
  have hG := pa_definableFun1_cAxGSw hPA ha hd2 hh2
  have h2_fall :=
    (Definable1.eq_funs ha hd2).and
      ((Definable1.eq_funs hfpl' (pa_definableFun1_sndC_f hPA hrest2)).and
        ((Definable1.eq_const_right (c := zeroA A) hfmt').and
          ((Definable1.eq_funs hfmw' hw5).and
            ((Definable1.eq_funs hfmd' (pa_definableFun1_fstC_f hPA hrest2)).and
              (Definable1.eq_const_right (c := zeroA A) hfmh')))))
  have h2_nofall :=
    (Definable1.eq_funs ha hd2).not.and
      ((Definable1.eq_funs hfpl' hrest2).and
        ((((Definable1.eq_funs ha hh2).not.and (Definable1.eq_funs hfmt' hG)).or
          ((Definable1.eq_funs ha hh2).and (Definable1.eq_const_right (c := zeroA A) hfmt'))).and
          ((Definable1.eq_funs hfmw' hw5).and
            ((Definable1.eq_const_right (c := zeroA A) hfmd').and
              (Definable1.eq_const_right (c := zeroA A) hfmh')))))
  have h2 :=
    (Definable1.eq_const_right (c := zeroA A) htag).not.and
      ((Definable1.eq_const_right (c := ofNatA A 1) htag).not.and
        (h2_fall.or h2_nofall))
  refine Definable1.equiv (fun z => ?_) (h0.or (h1.or h2))
  dsimp only [cStepPlA, cDecodeStepA, cStepCmdA]
  by_cases ht0 : fstC A (fc z) = zeroA A
  · rw [ite_eq_left ht0]
    dsimp only
    constructor
    · intro hs
      left
      by_cases hsum : addA A (fmt z) (fmh z) = ofNatA A 1
      · rw [ite_eq_left hsum] at hs; cases hs
      · rw [ite_eq_right hsum] at hs
        have hmk := Option.some.inj hs
        have hpl := (congrArg Prod.fst hmk).symm
        have hm := congrArg Prod.snd hmk
        exact ⟨ht0, hsum, hpl, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
          (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩
    · rintro (⟨_, hsum, hpl, hmt, hmw, hmd, hmh⟩ | ⟨h01, _⟩ | ⟨h00, _⟩)
      · simp only [ite_eq_right hsum, hpl, hmt, hmw, hmd, hmh]
      · exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ (ht0.symm.trans h01).symm)
      · exact False.elim (h00 ht0)
  · by_cases ht1 : fstC A (fc z) = ofNatA A 1
    · rw [ite_eq_right ht0, ite_eq_left ht1]
      dsimp only
      constructor
      · intro hs
        right; left
        split_ifs at hs with heq
        · have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact ⟨ht1, hpl, Or.inl ⟨heq, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩⟩
        · have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact ⟨ht1, hpl, Or.inr ⟨heq, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩⟩
      · rintro (⟨hz, _⟩ | ⟨_, hpl, (⟨heq, ht, hw, hd, hh⟩ | ⟨hne, ht, hw, hd, hh⟩)⟩ | ⟨_, hne1, _⟩)
        · exact False.elim (ht0 hz)
        · simp only [ite_eq_left heq, hpl, ht, hw, hd, hh]
        · simp only [ite_eq_right hne, hpl, ht, hw, hd, hh]
        · exact False.elim (hne1 ht1)
    · rw [ite_eq_right ht0, ite_eq_right ht1]
      dsimp only
      constructor
      · intro hs
        right; right
        refine ⟨ht0, ht1, ?_⟩
        by_cases had : subA A (fstC A (fc z)) (ofNatA A 2) =
          addA A (fmd z) (fstC A (sndC A (sndC A (fc z))))
        · rw [ite_eq_left had] at hs
          have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact Or.inl ⟨had, hpl, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩
        · rw [ite_eq_right had] at hs
          have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          refine Or.inr ⟨had, hpl, ?_, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩
          by_cases hah : subA A (fstC A (fc z)) (ofNatA A 2) =
            addA A (fmh z) (fstC A (sndC A (fc z)))
          · right; refine ⟨hah, ?_⟩
            have ht' := (congrArg CMemA.t hm).symm
            simpa [had, hah] using ht'
          · left; refine ⟨hah, ?_⟩
            have ht' := (congrArg CMemA.t hm).symm
            simpa [had, hah] using ht'
      · rintro (⟨hz, _⟩ | ⟨h01, _⟩ | ⟨_, _, htr⟩)
        · exact False.elim (ht0 hz)
        · exact False.elim (ht1 h01)
        · rcases htr with ⟨had, hpl, ht, hw, hd, hh⟩ | ⟨had, hpl, hgh, hw, hd, hh⟩
          · simp only [ite_eq_left had, hpl, ht, hw, hd, hh]
          · rcases hgh with ⟨hah, ht⟩ | ⟨hah, ht⟩
            · simp only [ite_eq_right had, ite_eq_left (And.intro had hah), hpl, ht, hw, hd, hh]
            · have hnot :
                ¬ (subA A (fstC A (fc z)) (ofNatA A 2) ≠
                addA A (fmd z) (fstC A (sndC A (sndC A (fc z)))) ∧
                subA A (fstC A (fc z)) (ofNatA A 2) ≠ addA A (fmh z) (fstC A (sndC A (fc z)))) :=
                fun h => h.2 hah
              simp only [ite_eq_right had, ite_eq_right hnot, hpl, ht, hw, hd, hh]

private theorem pa_sub_succ_one (w : A) : subA A (succA A w) (ofNatA A 1) = w := by
  exact pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA, pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero])

private theorem pa_definableFun2_beta {fa fb : A → A} {fi : A → A}
    (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb) (hfi : DefinableFun1 A fi) :
    DefinableFun2 A (fun x y => betaA A (fa x) (fb x) (fi y)) := by
  have heq : (fun x y => betaA A (fa x) (fb x) (fi y)) =
      (fun x y => modA A (fa x) (addA A (ofNatA A 1) (mulA A (succA A (fi y)) (fb x)))) := by
    funext x y; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  rw [heq]
  exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
    (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
      (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right (DefinableFun1.succ.comp hfi))
        (DefinableFun2.comp_left hfb)))

theorem pa_definable1_cEnumStepNone {fst : A → A} (hfst : DefinableFun1 A fst) :
    Definable1 A (fun x => cEnumStepA A (decodeCStoreA A (fst x)) = none) := by
  have hnp := pa_definableFun1_cFstA_f hPA hfst
  have hpl := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hfst)
  have hm := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hfst)
  have hmt := pa_definableFun1_cFstA_f hPA hm
  have hmh :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm))
  have hc0 := pa_definableFun1_pairC_f hPA (DefinableFun1.const (zeroA A)) hnp
  have hc1 := pa_definableFun1_sub_f hPA hpl (DefinableFun1.const (ofNatA A 1))
  have hnone_of : ∀ {fc : A → A}, DefinableFun1 A fc →
      Definable1 A (fun x =>
        fstC A (fc x) = zeroA A ∧
        addA A (decodeCMemA A (cSndA A (cSndA A (fst x)))).t
          (decodeCMemA A (cSndA A (cSndA A (fst x)))).h = ofNatA A 1) := by
    intro fc hfc
    exact (Definable1.eq_const_right (c := zeroA A) (pa_definableFun1_fstC_f hPA hfc)).and
      (Definable1.eq_const_right (c := ofNatA A 1) (pa_definableFun1_add_f hmt hmh))
  have hdef :=
    ((Definable1.eq_const_right (c := zeroA A) hpl).and (hnone_of hc0)).or
    ((Definable1.eq_const_right (c := zeroA A) hpl).not.and (hnone_of hc1))
  refine Definable1.equiv (fun x => ?_) hdef
  unfold cEnumStepA decodeCStoreA
  set mx := decodeCMemA A (cSndA A (cSndA A (fst x)))
  by_cases hpl0 : cFstA A (cSndA A (fst x)) = zeroA A
  · constructor
    · intro h
      dsimp only at h; rw [ite_eq_left hpl0] at h
      left
      cases hcmd : cStepPlA A (pairC A (zeroA A) (cFstA A (fst x))) mx with
      | none => exact ⟨hpl0, (pa_cStepPlA_none_iff _ mx).mp hcmd⟩
      | some res => rcases res with ⟨_, _⟩; rw [hcmd] at h; cases h
    · rintro (⟨_, hc⟩ | ⟨hne, _⟩)
      · dsimp only; rw [ite_eq_left hpl0, (pa_cStepPlA_none_iff _ mx).mpr hc]
      · exact False.elim (hne hpl0)
  · constructor
    · intro h
      dsimp only at h; rw [ite_eq_right hpl0] at h
      right
      cases hcmd : cStepPlA A (subA A (cFstA A (cSndA A (fst x))) (ofNatA A 1)) mx with
      | none => exact ⟨hpl0, (pa_cStepPlA_none_iff _ mx).mp hcmd⟩
      | some res => rcases res with ⟨_, _⟩; rw [hcmd] at h; cases h
    · rintro (⟨h0, _⟩ | ⟨_, hc⟩)
      · exact False.elim (hpl0 h0)
      · dsimp only; rw [ite_eq_right hpl0, (pa_cStepPlA_none_iff _ mx).mpr hc]

/-! ### Coded Command-Tail Execution & Concatenation -/

/-- One step of executing a coded command tail `tail : A` on memory `m : CMemA A`. -/
noncomputable def cTailStepCode (A : Type) [L_arith.Structure A] (z z' : A) : Prop :=
  let t₁ := cFstA A z
  let m₁ := decodeCMemA A (cSndA A z)
  let t₂ := cFstA A z'
  let m₂ := decodeCMemA A (cSndA A z')
  ∃ w : A, t₁ = succA A w ∧ cStepPlA A w m₁ = some (t₂, m₂)

theorem pa_definable2_cTailStepCode : Definable2 A (cTailStepCode A) := by
  refine Definable2.of_pair hPA ?_
  have hz := pa_definableFun1_cFst hPA
  have hz' := pa_definableFun1_cSnd hPA
  have ht₁ := pa_definableFun1_cFstA_f hPA hz
  have hm₁ := pa_definableFun1_cSndA_f hPA hz
  have ht₂ := pa_definableFun1_cFstA_f hPA hz'
  have hm₂ := pa_definableFun1_cSndA_f hPA hz'
  have hw := pa_definableFun1_sub_f hPA ht₁ (DefinableFun1.const (ofNatA A 1))
  have hmt₁ := pa_definableFun1_cFstA_f hPA hm₁
  have hmw₁ := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hm₁)
  have hmd₁ :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₁))
  have hmh₁ :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₁))
  have hmt₂ := pa_definableFun1_cFstA_f hPA hm₂
  have hmw₂ := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hm₂)
  have hmd₂ :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₂))
  have hmh₂ :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₂))
  have hdef := (Definable1.eq_const_right (c := zeroA A) ht₁).not.and
    (pa_definable_stepPlRel hPA hw ht₂ hmt₁ hmw₁ hmd₁ hmh₁ hmt₂ hmw₂ hmd₂ hmh₂)
  refine Definable1.equiv (fun x => ?_) hdef
  show cTailStepCode A (cFstA A x) (cSndA A x) ↔ _
  unfold cTailStepCode
  constructor
  · rintro ⟨w, ht1eq, hcmd⟩
    have hw_sub : subA A (cFstA A (cFstA A x)) (ofNatA A 1) = w := by
      rw [ht1eq]; exact pa_sub_succ_one hPA w
    refine ⟨by rw [ht1eq]; exact (basicLaws_of_model hPA).succ_ne_zero w, ?_⟩
    rw [hw_sub]; exact hcmd
  · rintro ⟨hne, hcmd⟩
    rcases pa_cases hPA (cFstA A (cFstA A x)) with h0 | ⟨w, hw⟩
    · exact False.elim (hne h0)
    · have hw_sub : subA A (cFstA A (cFstA A x)) (ofNatA A 1) = w := by
        rw [hw]; exact pa_sub_succ_one hPA w
      refine ⟨w, hw, ?_⟩
      rwa [← hw_sub]

/-! ### Proof Compiler Helpers, `cWord*` Gadgets & `cEnumHaltsA_of_cInconsistentA` -/

noncomputable def cWrapCmdA (A : Type) [L_arith.Structure A] (cmd : CCmdA A) (tail : A) : A :=
  match cmd with
  | .shift => cWordShiftA A tail
  | .mp x => cWordMpA A x tail
  | .ax a x y => cWordAxA A a x y tail

noncomputable def cConsCmdA (A : Type) [L_arith.Structure A] (cmd : CCmdA A) (tail : A) : A :=
  succA A (cWrapCmdA A cmd tail)

theorem pa_cDecodeStepA_wrapCmd (cmd : CCmdA A) (tail : A) :
    cDecodeStepA A (cWrapCmdA A cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift => exact pa_cDecodeStepA_wordShift hPA tail
  | mp x => exact pa_cDecodeStepA_wordMp hPA x tail
  | ax a x y => exact pa_cDecodeStepA_wordAx hPA a x y tail

private theorem pa_zero_lt_succ (k : A) : ltA A (zeroA A) (succA A k) :=
  ⟨k, pa_zero_add hPA (succA A k)⟩

omit hPA in

open Classical in

/-! ### Explicit `cWord*` Gadgets & Compilation of `CProofA` -/

noncomputable def cWordShiftRepA (A : Type) [L_arith.Structure A] : ℕ → A → A
  | 0, tail => tail
  | n + 1, tail => cConsCmdA A .shift (cWordShiftRepA A n tail)

open Classical in

open Classical in

noncomputable def IsStackExt (A : Type) [L_arith.Structure A] (k W' W : A) : Prop :=
  ∃ c d : A, betaA A c d (zeroA A) = W' ∧
    (∀ m : A, ltA A m k → betaA A c d (succA A m) = sndC A (betaA A c d m)) ∧
    betaA A c d k = W

theorem pa_definable1_isStackExt {fk fW' fW : A → A}
    (hfk : DefinableFun1 A fk) (hfW' : DefinableFun1 A fW') (hfW : DefinableFun1 A fW) :
    Definable1 A (fun x => IsStackExt A (fk x) (fW' x) (fW x)) := by
  have hpx := pa_definableFun1_cFst hPA
  have hpp := pa_definableFun1_cSnd hPA
  have hc := pa_definableFun1_cFstA_f hPA hpp
  have hd := pa_definableFun1_cSndA_f hPA hpp
  have hb0 := pa_definableFun1_beta hPA hc hd (DefinableFun1.const (zeroA A))
  have hbk := pa_definableFun1_beta hPA hc hd (hfk.comp hpx)
  have hbi2 := pa_definableFun2_beta hPA hc hd DefinableFun1.id
  have hbsi2 := pa_definableFun2_beta hPA hc hd DefinableFun1.succ
  have hsnd : Definable2 A (fun x y => x = sndC A y) :=
    Definable2.of_pair hPA
      (Definable1.eq_funs (pa_definableFun1_cFst hPA)
        (pa_definableFun1_sndC_f hPA (pa_definableFun1_cSnd hPA)))
  have hstep := Definable2.app2 hsnd hbsi2 hbi2
  have hall := Definable1.all
    ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left
      (hfk.comp hpx))).imp hstep)
  have hex := pa_definable1_ex hPA
    (R := fun x p =>
      betaA A (cFstA A p) (cSndA A p) (zeroA A) = fW' x ∧
      (∀ m : A, ltA A m (fk x) →
        betaA A (cFstA A p) (cSndA A p) (succA A m) = sndC A (betaA A (cFstA A p) (cSndA A p) m)) ∧
      betaA A (cFstA A p) (cSndA A p) (fk x) = fW x)
    ((Definable1.eq_funs hb0 (hfW'.comp hpx)).and (hall.and (Definable1.eq_funs hbk
      (hfW.comp hpx))))
  refine Definable1.equiv (fun x => ?_) hex
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨cPairA A c d, by simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h⟩
  · rintro ⟨p, h⟩
    exact ⟨cFstA A p, cSndA A p, h⟩

theorem pa_isStackExt_zero (W : A) : IsStackExt A (zeroA A) W W := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) W with ⟨c, d, _, h0⟩
  exact ⟨c, d, h0, fun m hm => False.elim (pa_not_lt_zero hPA m hm), h0⟩

theorem pa_isStackExt_cons {k W' W : A} (x : A) (h : IsStackExt A k W' W) :
    IsStackExt A (succA A k) (pairC A x W') W := by
  rcases h with ⟨c, d, h0, hstep, hk⟩
  have hP : Definable1 A (fun m => ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i) := by
    have hb :=
      pa_definableFun1_beta hPA (DefinableFun1.const c) (DefinableFun1.const d) DefinableFun1.id
    have hc' := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hd' := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hb0 := pa_definableFun1_beta hPA hc' hd' (DefinableFun1.const (zeroA A))
    have hbs := pa_definableFun2_beta hPA hc' hd' DefinableFun1.succ
    exact Definable1.ex_pair hPA
      (R := fun m c' d' => betaA A c' d' (zeroA A) = pairC A x W' ∧
        ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i)
      ((Definable1.eq_funs hb0 (DefinableFun1.const (pairC A x W'))).and
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
            (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))).imp
          (Definable2.eq_fun2 hbs (DefinableFun2.comp_right hb)))))
  have hex : ∀ m : A, ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (pairC A x W') with ⟨c0, d0, _, hc0⟩
      rcases pa_beta_extend hPA c0 d0 (ofNatA A 1) (betaA A c d (zeroA A)) with ⟨c', d', hagree, h1⟩
      refine ⟨c', d', (hagree (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1))).trans hc0,
        fun i hi => ?_⟩
      rw [pa_le_antisymm hPA hi (pa_zero_le hPA i)]
      exact h1
    · rintro m ⟨c', d', hc'0, hc'i⟩
      rcases pa_beta_extend hPA c' d' (succA A (succA A m)) (betaA A c d (succA A m)) with
        ⟨c'', d'', hagree, hs⟩
      refine ⟨c'', d'', (hagree (zeroA A) (pa_zero_lt_succ hPA _)).trans hc'0, fun i hi => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with him | rfl
      · have hilt : ltA A (succA A i) (succA A (succA A m)) := by
          rcases him with ⟨u, hu⟩
          exact ⟨u, by rw [← hu, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]⟩
        rw [hagree _ hilt, hc'i i him]
      · exact hs
  rcases hex k with ⟨c', d', hc'0, hc'i⟩
  refine ⟨c', d', hc'0, fun m hm => ?_, ?_⟩
  · rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
    · rw [hc'i (zeroA A) (pa_zero_le hPA k), hc'0, h0, pa_sndC_pairC hPA]
    · have hm'_lt : ltA A m' k := by
        rcases hm with ⟨u, hu⟩
        rw [pa_succ_add hPA] at hu
        exact ⟨u, (basicLaws_of_model hPA).succ_inj hu⟩
      have hm'_le : leA A m' k := ((pa_lt_iff_le_and_ne hPA).mp hm'_lt).1
      have hsm'_le : leA A (succA A m') k := (pa_lt_succ_iff_le hPA).mp hm
      rw [hc'i (succA A m') hsm'_le, hc'i m' hm'_le, hstep m' hm'_lt]
  · rw [hc'i k (pa_le_refl hPA k), hk]







end EnumStepPA

end EnumeratorArith

end Turing.Arithmetic.Model
