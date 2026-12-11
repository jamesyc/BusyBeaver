/-
The concatenation argument is generalized from Cryptids CProofArith.
Copyright (c) 2026 Google LLC. Released under Apache 2.0.
-/
module
public import Turing.ClassicalProof.Arithmetic.CertificateVerification
@[expose] public section

namespace Turing.Arithmetic.BetaTraces
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model
variable {A : Type} [L_arith.Structure A]

/-- A bounded arithmetic trace for any relation on coded states. -/
noncomputable def Trace (R : A → A → Prop) (n a b first last : A) : Prop :=
  betaA A a b (zeroA A) = first ∧
  (∀ i, ltA A i n → R (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b n = last

variable (hPA : A ⊨ PA) {R : A → A → Prop}
include hPA

theorem refl (x : A) : ∃ a b, Trace R (zeroA A) a b x x := by
  obtain ⟨a, b, _, first⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) x
  exact ⟨a, b, first, fun i hi => (pa_not_lt_zero hPA i hi).elim, first⟩

theorem single {x y : A} (edge : R x y) : ∃ a b, Trace R (ofNatA A 1) a b x y := by
  obtain ⟨a₀, b₀, _, first⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) x
  obtain ⟨a, b, agrees, last⟩ := pa_beta_extend hPA a₀ b₀ (ofNatA A 1) y
  have lt01 : ltA A (zeroA A) (ofNatA A 1) :=
    (pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1)
  refine ⟨a, b, (agrees _ lt01).trans first, ?_, last⟩
  intro i hi
  obtain ⟨k, hk, rfl⟩ := pa_lt_ofNat_cases hPA hi
  have zero : k = 0 := by omega
  subst k
  simpa only [pa_ofNat_zero, agrees _ lt01, first,
    show succA A (zeroA A) = ofNatA A 1 from rfl, last] using edge

theorem trans {k₁ a₁ b₁ k₂ a₂ b₂ : A} {st₀ st₁ st₂ : A}
    (h1 : Trace R k₁ a₁ b₁ st₀ st₁)
    (h2 : Trace R k₂ a₂ b₂ st₁ st₂) :
    ∃ a b : A, Trace R (addA A k₁ k₂) a b st₀ st₂ := by
  have hP : Definable1 A (fun m => ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j)) := by
    have h_b1 : DefinableFun1 A (betaA A a₁ b₁) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₁) (DefinableFun1.const b₁) DefinableFun1.id
    have h_b2 : DefinableFun1 A (betaA A a₂ b₂) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₂) (DefinableFun1.const b₂) DefinableFun1.id
    have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
    let fm : A → A := cFstA A
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hfm : DefinableFun1 A fm := pa_definableFun1_cFst hPA
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u_i : DefinableFun2 A (fun u i => betaA A (fa u) (fb u) i) := by
      have heq : (fun u i => betaA A (fa u) (fb u) i) =
          (fun u i => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A i) (fb u)))) := by
        funext u i; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have hbeta_u_kj : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) (addA A k₁ j)) := by
      have heq : (fun u j => betaA A (fa u) (fb u) (addA A k₁ j)) =
          (fun u j => modA A (fa u) (addA A (ofNatA A 1)
            (mulA A (addA A (ofNatA A 1) (addA A k₁ j)) (fb u)))) := by
        funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul
            (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
              (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const k₁) DefinableFun2.snd))
            (DefinableFun2.comp_left hfb)))
    have hc1 : Definable1 A (fun u => ∀ i : A,
      leA A i k₁ → betaA A (fa u) (fb u) i = betaA A a₁ b₁ i) :=
      Definable1.all
        ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.const k₁)).imp
          (Definable2.eq_fun2 hbeta_u_i (DefinableFun2.comp_right h_b1)))
    have hc2 : Definable1 A (fun u => ∀ j : A,
      leA A j (fm u) → betaA A (fa u) (fb u) (addA A k₁ j) = betaA A a₂ b₂ j) :=
      Definable1.all
        ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.comp_left hfm)).imp
          (Definable2.eq_fun2 hbeta_u_kj (DefinableFun2.comp_right h_b2)))
    exact Definable1.ex_pair hPA
      (R := fun m a b =>
        (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
        (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j))
      (hc1.and hc2)
  have hex : ∀ m : A, ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j) := by
    refine pa_induction hPA hP ?_ ?_
    · refine ⟨a₁, b₁, fun _ _ => rfl, fun j hj => ?_⟩
      have hj0 : j = zeroA A := pa_le_antisymm hPA hj (pa_zero_le hPA j)
      rw [hj0, (basicLaws_of_model hPA).add_zero, h1.2.2, h2.1]
    · rintro m ⟨a, b, ha1, ha2⟩
      rcases pa_beta_extend hPA a b (addA A k₁ (succA A m)) (betaA A a₂ b₂ (succA A m)) with
        ⟨a', b', hagree, hs⟩
      refine ⟨a', b', fun i hi => ?_, fun j hj => ?_⟩
      · have hilt : ltA A i (addA A k₁ (succA A m)) := by
          rcases hi with ⟨d, hd⟩
          refine ⟨addA A d m, ?_⟩
          rw [← (basicLaws_of_model hPA).add_succ, ← pa_add_assoc hPA, hd, (basicLaws_of_model hPA).add_succ]
        rw [hagree i hilt, ha1 i hi]
      · rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · have hjlt : ltA A (addA A k₁ j) (addA A k₁ (succA A m)) := by
            rcases hjm with ⟨d, hd⟩
            refine ⟨d, ?_⟩
            rw [← hd, (basicLaws_of_model hPA).add_succ, pa_add_assoc hPA, (basicLaws_of_model hPA).add_succ]
          rw [hagree _ hjlt, ha2 j hjm]
        · exact hs
  rcases hex k₂ with ⟨a, b, ha1, ha2⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [ha1 (zeroA A) (pa_zero_le hPA k₁), h1.1]
  · intro i hi
    rcases pa_le_total hPA k₁ i with hk1_le_i | hi_le_k1
    · rcases hk1_le_i with ⟨j, rfl⟩
      have hj_lt_k2 : ltA A j k₂ := by
        rcases hi with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [pa_add_assoc hPA] at hd
        exact pa_add_left_cancel hPA hd
      have hj_le_k2 : leA A j k₂ := ((pa_lt_iff_le_and_ne hPA).mp hj_lt_k2).1
      have hsj_le_k2 : leA A (succA A j) k₂ := by
        rcases hj_lt_k2 with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
      rw [ha2 j hj_le_k2, ← (basicLaws_of_model hPA).add_succ k₁ j, ha2 (succA A j) hsj_le_k2]
      exact h2.2.1 j hj_lt_k2
    · by_cases hik : i = k₁
      · subst hik
        have hk2_pos : ltA A (zeroA A) k₂ := by
          rcases hi with ⟨d, hd⟩
          refine ⟨d, ?_⟩
          rw [pa_zero_add hPA]
          exact pa_add_left_cancel hPA hd
        have h1_le_k2 : leA A (ofNatA A 1) k₂ := by
          rcases hk2_pos with ⟨d₀, hd₀⟩
          refine ⟨d₀, ?_⟩
          rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, ← hd₀,
            pa_zero_add hPA]
        have hzero_le : leA A (zeroA A) k₂ := pa_zero_le hPA k₂
        have hleft : betaA A a b i = betaA A a₂ b₂ (zeroA A) := by
          conv_lhs => rw [← (basicLaws_of_model hPA).add_zero i]
          exact ha2 (zeroA A) hzero_le
        have hright : betaA A a b (succA A i) = betaA A a₂ b₂ (succA A (zeroA A)) := by
          conv_lhs => rw [← (basicLaws_of_model hPA).add_zero i, ← (basicLaws_of_model hPA).add_succ i (zeroA A)]
          exact ha2 (succA A (zeroA A)) h1_le_k2
        rw [hleft, hright]
        exact h2.2.1 (zeroA A) hk2_pos
      · have hi_lt : ltA A i k₁ := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_le_k1, hik⟩
        have hsi_le : leA A (succA A i) k₁ := by
          rcases hi_lt with ⟨d, hd⟩
          exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
        rw [ha1 i hi_le_k1, ha1 (succA A i) hsi_le]
        exact h1.2.1 i hi_lt
  · rw [ha2 k₂ (pa_le_refl hPA k₂), h2.2.2]


end Turing.Arithmetic.BetaTraces
