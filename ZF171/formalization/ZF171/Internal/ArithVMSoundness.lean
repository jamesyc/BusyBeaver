/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.Internal.ArithVM

/-!
# Arithmetic VM Soundness (`ArithVMSoundness`)

Proves the converse of `ZfcIndependentTm.Sigma1.recordMachine_sigma1Halts_of_rmHalts` inside
**any** first-order model `A ⊨ PA` (including nonstandard models):

  `(A ⊨ sigma1Halts recordMachine) → ArithRMHalts A logicalRegisterProgram (arithRecordCanonicalState A)`

Combined with `recordMachine_sigma1Halts_of_rmHalts`, this yields the full internal `PA`
biconditional between `recordMachine` halting and `logicalRegisterProgram` halting from
`arithRecordCanonicalState A`.
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open ZF171.VM.TreeData

open _root_.FirstOrder _root_.FirstOrder.Language
open ZfcIndependentTm
open ZF171.Verification
open ZfcIndependentTm.VMCorrectness
open ZF171.Interop.RegisterMachine.Tape ZF171.Interop.RegisterMachine.Tape.LeftShiftArithHW
open ZF171.Interop.Machine.DecoderWindow Turing.RegisterMachine.UnaryFrame
open ZF171.Interop.RegisterMachine

/-! ## 1. Determinism and Budget Subtraction for `ArithStepA` and `ArithRMStep` -/

section Determinism

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in private theorem ofNat_zero_eq' : ofNatA A 0 = zeroA A := rfl
omit hPA in private theorem ofNat_one_eq' : ofNatA A 1 = succA A (zeroA A) := rfl

private theorem pa_ofNat_succ_ne_zero (n : ℕ) : ofNatA A (n + 1) ≠ zeroA A :=
  pa_succ_ne_zero hPA (ofNatA A n)

theorem arithStepA_det {N : ℕ} {M : TM N} {z z₁ z₂ : A}
    (h1 : ArithStepA A M z z₁) (h2 : ArithStepA A M z z₂) : z₁ = z₂ := by
  unfold ArithStepA at h1 h2
  rcases h1 with ⟨hq0, rfl⟩ | ⟨q1, b1, hq1, hb1, htr1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨q2, _, hq2, _, _⟩
    · rfl
    · exact absurd (hq2.symm.trans hq0) (pa_ofNat_succ_ne_zero hPA q2.val)
  · rcases h2 with ⟨hq0, _⟩ | ⟨q2, b2, hq2, hb2, htr2⟩
    · exact absurd (hq1.symm.trans hq0) (pa_ofNat_succ_ne_zero hPA q1.val)
    · have hqeq : q1 = q2 := by
        have hnat := pa_ofNat_inj hPA (hq1.symm.trans hq2)
        exact Fin.ext (by omega)
      have hbeq : b1 = b2 := by
        have hnat := pa_ofNat_inj hPA (hb1.symm.trans hb2)
        cases b1 <;> cases b2 <;> simp_all
      subst hqeq; subst hbeq
      cases hdir : (M.trans q1 b1).dir <;> simp only [hdir] at htr1 htr2 <;> exact htr1.trans
        htr2.symm

theorem arithRMStep_det {R P : ℕ} {prog : RMProg R P} {s s₁ s₂ : ArithRMState A R P}
    (h1 : ArithRMStep A prog s s₁) (h2 : ArithRMStep A prog s s₂) : s₁ = s₂ := by
  unfold ArithRMStep at h1 h2
  cases hpi : prog s.pc with
  | halt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | jmp tgt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | inc k nxt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | decNZ k zNxt nzNxt =>
    simp only [hpi] at h1 h2
    rcases h1 with ⟨hz1, rfl⟩ | ⟨r1, hs1, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨r2, hs2, _⟩
      · rfl
      · exact absurd (hs2.symm.trans hz1) (pa_succ_ne_zero hPA r2)
    · rcases h2 with ⟨hz2, _⟩ | ⟨r2, hs2, rfl⟩
      · exact absurd (hs1.symm.trans hz2) (pa_succ_ne_zero hPA r1)
      · have hr : r1 = r2 := pa_succ_inj hPA (hs1.symm.trans hs2)
        subst hr; rfl

theorem arithRMStepCode_det {R P : ℕ} {prog : RMProg R P} {u v₁ v₂ : A}
    (h1 : ArithRMStepCode A prog u v₁) (h2 : ArithRMStepCode A prog u v₂) : v₁ = v₂ := by
  rcases h1 with ⟨s1, s1', hu1, rfl, hst1⟩
  rcases h2 with ⟨s2, s2', hu2, rfl, hst2⟩
  have hs : s1 = s2 := pa_encodeRMState_inj hPA (hu1.symm.trans hu2)
  subst hs
  exact congrArg (encodeRMStateA A) (arithRMStep_det hPA hst1 hst2)

private theorem pa_definableFun1_beta_ab (a b : A) :
    DefinableFun1 A (fun i => betaA A a b i) := by
  have heq : (fun i => betaA A a b i) =
      fun i => modA A a (addA A (ofNatA A 1) (mulA A (succA A i) b)) := by
    funext i
    simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  rw [heq]
  exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
    (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
      (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))

/-- Shifted agreement of two `ArithReachesA` traces starting from the same config at offset `i₀`. -/
theorem arithReachesA_shift_agree {N : ℕ} {M : TM N}
    {k a b z₀ zₖ m am bm z₁ i₀ : A}
    (h1 : ArithReachesA A M k a b z₀ zₖ)
    (h2 : ArithReachesA A M m am bm (betaA A a b i₀) z₁) :
    ∀ j : A, leA A (addA A i₀ j) k → leA A j m →
      betaA A a b (addA A i₀ j) = betaA A am bm j := by
  have hdef : Definable1 A (fun j =>
      leA A (addA A i₀ j) k → leA A j m → betaA A a b (addA A i₀ j) = betaA A am bm j) := by
    have hadd := DefinableFun1.add_left i₀
    have hle1 : Definable1 A (fun j => leA A (addA A i₀ j) k) :=
      Definable1.comp2 Definable2.le hadd (DefinableFun1.const k)
    have hle2 : Definable1 A (fun j => leA A j m) :=
      Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const m)
    have heq : Definable1 A (fun j => betaA A a b (addA A i₀ j) = betaA A am bm j) :=
      Definable1.eq_funs ((pa_definableFun1_beta_ab hPA a b).comp hadd)
        (pa_definableFun1_beta_ab hPA am bm)
    exact hle1.imp (hle2.imp heq)
  refine pa_induction hPA hdef ?_ ?_
  · intro _ _
    rw [pa_add_zero hPA, h2.1]
  · intro j ih hle_k hle_m
    have hlt1 : ltA A (addA A i₀ j) k := by
      rcases hle_k with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_add_succ hPA, pa_add_succ hPA, pa_succ_add hPA]⟩
    have hlt2 : ltA A j m := by
      rcases hle_m with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hle1' : leA A (addA A i₀ j) k := ((pa_lt_iff_le_and_ne hPA).mp hlt1).1
    have hle2' : leA A j m := ((pa_lt_iff_le_and_ne hPA).mp hlt2).1
    have hcur := ih hle1' hle2'
    have hs1 := h1.2.1 (addA A i₀ j) hlt1
    have hs2 := h2.2.1 j hlt2
    rw [← hcur] at hs2
    rw [pa_add_succ hPA]
    exact arithStepA_det hPA hs1 hs2

/-- Once an `ArithReachesA` trace reaches a halted config (`cFstA = 0`), it stays constant. -/
theorem arithReachesA_halted_const {N : ℕ} {M : TM N}
    {m a b z₀ z₁ t : A}
    (hr : ArithReachesA A M m a b z₀ z₁)
    (hh : cFstA A (betaA A a b t) = zeroA A) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t := by
  have hdef : Definable1 A (fun d =>
      leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t) := by
    have hadd := DefinableFun1.add_left t
    have hle : Definable1 A (fun d => leA A (addA A t d) m) :=
      Definable1.comp2 Definable2.le hadd (DefinableFun1.const m)
    have heq : Definable1 A (fun d => betaA A a b (addA A t d) = betaA A a b t) :=
      Definable1.eq_funs ((pa_definableFun1_beta_ab hPA a b).comp hadd)
        (DefinableFun1.const (betaA A a b t))
    exact hle.imp heq
  refine pa_induction hPA hdef ?_ ?_
  · intro _; rw [pa_add_zero hPA]
  · intro d ih hle
    have hlt : ltA A (addA A t d) m := by
      rcases hle with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, pa_add_succ hPA, pa_add_succ hPA, pa_succ_add hPA]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hstep := hr.2.1 (addA A t d) hlt
    rw [hcur] at hstep
    have hstay : ArithStepA A M (betaA A a b t) (betaA A a b t) := Or.inl ⟨hh, rfl⟩
    rw [pa_add_succ hPA]
    exact arithStepA_det hPA hstep hstay

/-- **Core TM Budget-Advancement Lemma**: given a halting trace `(k, a, b)` ending at `z_halt`
(`cFstA z_halt = 0`), any `ArithReach` from `beta a b i₀` to a non-halted config `z₁`
(`cFstA z₁ ≠ 0`) lands strictly within `k` at some `i₁ = i₀ + m ≤ k`; and if `z₁ ≠ beta a b i₀`,
the remaining distance strictly decreases (`d₁ < d₀`). -/
theorem arithReachesA_advance_nonhalted {N : ℕ} {M : TM N}
    {k a b z₀ z_halt i₀ d₀ z₁ : A}
    (hhalt_tr : ArithReachesA A M k a b z₀ z_halt)
    (hq_halt : cFstA A z_halt = zeroA A)
    (hid : addA A i₀ d₀ = k)
    (hreach : ArithReach A M (betaA A a b i₀) z₁)
    (hz1_live : cFstA A z₁ ≠ zeroA A) :
    ∃ m d₁ : A, addA A m d₁ = d₀ ∧ addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = z₁ ∧ (betaA A a b i₀ ≠ z₁ → ltA A d₁ d₀) := by
  rcases hreach with ⟨m, am, bm, hr_m⟩
  rcases pa_le_total hPA m d₀ with ⟨d₁, hmd⟩ | ⟨r, hdr⟩
  · have him_le_k : leA A (addA A i₀ m) k :=
      ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid]⟩
    have hag := arithReachesA_shift_agree hPA hhalt_tr hr_m m him_le_k (pa_le_refl hPA m)
    rw [hr_m.2.2] at hag
    refine ⟨m, d₁, hmd, by rw [pa_add_assoc hPA, hmd, hid], hag, fun hne => ?_⟩
    have hm_ne : m ≠ zeroA A := by
      intro hm0
      rw [hm0, pa_add_zero hPA] at hag
      exact hne hag
    rcases pa_cases hPA m with hm0 | ⟨m', rfl⟩
    · exact absurd hm0 hm_ne
    · refine ⟨m', ?_⟩
      rw [pa_add_succ hPA, pa_add_comm hPA d₁ m', ← pa_succ_add hPA, hmd]
  -- Contradiction: `d₀ ≤ m` implies `hr_m` hits `z_halt` at step `d₀` and stutters to `z₁ = z_halt`
  · have hd0_le_m : leA A d₀ m := ⟨r, hdr⟩
    have hag := arithReachesA_shift_agree hPA hhalt_tr hr_m d₀
      (by rw [hid]; exact pa_le_refl hPA k) hd0_le_m
    rw [hid, hhalt_tr.2.2] at hag
    have hq_d0 : cFstA A (betaA A am bm d₀) = zeroA A := by rw [← hag]; exact hq_halt
    have hconst := arithReachesA_halted_const hPA hr_m hq_d0 r
      (by rw [hdr]; exact pa_le_refl hPA m)
    rw [hdr, hr_m.2.2] at hconst
    exact absurd (by rw [hconst, hq_d0]) hz1_live

/-- Strictly positive-step reachability (`≥ 1` `ArithStepA` step) inside `A ⊨ PA`. -/
def ArithReachPos {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ z₁ : A) : Prop :=
  ∃ z_mid : A, ArithStepA A M z₀ z_mid ∧ ArithReach A M z_mid z₁

theorem arithReachPos_trans_right {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReachPos A M z₀ z₁) (h2 : ArithReach A M z₁ z₂) :
    ArithReachPos A M z₀ z₂ := by
  rcases h1 with ⟨zm, hst, hr⟩
  exact ⟨zm, hst, arithReach_trans hPA hr h2⟩

theorem arithReachPos_of_ne {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hr : ArithReach A M z₀ z₁) (hne : z₀ ≠ z₁) : ArithReachPos A M z₀ z₁ := by
  rcases hr with ⟨m, am, bm, h0, hsteps, hm⟩
  rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
  · exact absurd (h0.symm.trans hm) hne
  · have h0lt : ltA A (zeroA A) (succA A m') :=
      (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA m')
    have hst0 : ArithStepA A M z₀ (betaA A am bm (succA A (zeroA A))) := by
      rw [← h0]; exact hsteps (zeroA A) h0lt
    -- Shift `(am, bm)` left by 1 to witness `ArithReach A M (beta am bm 1) z₁`
    have hP : Definable1 A (fun t => ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j)) := by
      let ft : A → A := cFstA A
      let fa : A → A := fun u => cFstA A (cSndA A u)
      let fb : A → A := fun u => cSndA A (cSndA A u)
      have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
      have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
        have heq : (fun u j => betaA A (fa u) (fb u) j) =
            fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
          funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
        rw [heq]
        exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
              (DefinableFun2.comp_left hfb)))
      have hbeta_rhs : DefinableFun1 A (fun j => betaA A am bm (succA A j)) :=
        (pa_definableFun1_beta_ab hPA am bm).comp DefinableFun1.succ
      exact Definable1.ex_pair hPA
        (R := fun t a' b' => ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hft)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
    have hshift : ∀ t : A, ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j) := by
      refine pa_induction hPA hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A am bm (succA A
          (zeroA A))) with
          ⟨a0, b0, _, h0'⟩
        exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
      · rintro t ⟨a', b', ha'⟩
        rcases pa_beta_extend hPA a' b' (succA A t) (betaA A am bm (succA A (succA A t))) with
          ⟨a'', b'', hag, hst⟩
        refine ⟨a'', b'', fun j hj => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjt | rfl
        · exact (hag j ((pa_lt_succ_iff_le hPA).mpr hjt)).trans (ha' j hjt)
        · exact hst
    rcases hshift m' with ⟨a', b', ha'⟩
    refine ⟨betaA A am bm (succA A (zeroA A)), hst0, m', a', b',
      ha' (zeroA A) (pa_zero_le hPA m'), fun j hj => ?_, (ha' m' (pa_le_refl hPA m')).trans hm⟩
    have hj_le : leA A j m' := ((pa_lt_iff_le_and_ne hPA).mp hj).1
    have hsj_le : leA A (succA A j) m' := by
      rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    rw [ha' j hj_le, ha' (succA A j) hsj_le]
    exact hsteps (succA A j) ((pa_lt_succ_iff_le hPA).mpr hsj_le)

/-- Strictly positive-step TM budget advancement: if `ArithReachPos A M (beta a b i₀) z₁`
with `cFstA z₁ ≠ 0`, then remaining distance strictly decreases (`d₁ < d₀`). -/
theorem arithReachesA_advance_pos {N : ℕ} {M : TM N}
    {k a b z₀ z_halt i₀ d₀ z₁ : A}
    (hhalt_tr : ArithReachesA A M k a b z₀ z_halt)
    (hq_halt : cFstA A z_halt = zeroA A)
    (hid : addA A i₀ d₀ = k)
    (hreach : ArithReachPos A M (betaA A a b i₀) z₁)
    (hz1_live : cFstA A z₁ ≠ zeroA A) :
    ∃ m d₁ : A, addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = z₁ ∧ ltA A d₁ d₀ := by
  rcases hreach with ⟨z_mid, hstep0, hrest⟩
  -- `d₀` must be `succ d₀'`, because if `d₀ = 0` then `beta i₀ = z_halt` so `z_mid = z_halt` and
  -- `z₁ = z_halt`
  rcases pa_cases hPA d₀ with rfl | ⟨d₀', rfl⟩
  · have hi_k : i₀ = k := by simpa [pa_add_zero hPA] using hid
    have hq_i0 : cFstA A (betaA A a b i₀) = zeroA A := by rw [hi_k, hhalt_tr.2.2]; exact hq_halt
    have hmid_eq : z_mid = betaA A a b i₀ := arithStepA_det hPA hstep0 (Or.inl ⟨hq_i0, rfl⟩)
    rcases hrest with ⟨m, am, bm, hr⟩
    have hq_0 : cFstA A (betaA A am bm (zeroA A)) = zeroA A := by rw [hr.1, hmid_eq]; exact hq_i0
    have hconst :=
      arithReachesA_halted_const hPA hr hq_0 m (by rw [pa_zero_add hPA]; exact pa_le_refl hPA m)
    rw [pa_zero_add hPA, hr.2.2] at hconst
    exact absurd (by rw [hconst, hq_0]) hz1_live
  · have hilt : ltA A i₀ k := ⟨d₀', by simpa [pa_add_succ hPA] using hid⟩
    have hmid_eq : z_mid = betaA A a b (succA A i₀) :=
      arithStepA_det hPA hstep0 (hhalt_tr.2.1 i₀ hilt)
    rw [hmid_eq] at hrest
    have hid' : addA A (succA A i₀) d₀' = k := by
      rw [pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
    rcases arithReachesA_advance_nonhalted hPA hhalt_tr hq_halt hid' hrest hz1_live with
      ⟨m, d₁, hmd, hid1, hbm, _⟩
    refine ⟨succA A m, d₁, ?_, ?_, ?_⟩
    · rw [pa_add_succ hPA, ← pa_succ_add hPA]; exact hid1
    · rw [pa_add_succ hPA, ← pa_succ_add hPA]; exact hbm
    · exact ⟨m, by rw [pa_add_succ hPA, pa_add_comm hPA d₁ m, hmd]⟩

end Determinism

/-! ## 2. Positive-Step Simulation (`ArithReachPos`) for Live `LeftShiftArithHW` Steps -/

section PositiveStep

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem twRun1_arithReachPos {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReachPos A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) :=
  twRun1_arithFirstStep hPA M Lext Rext stop f hrun

private theorem pa_two_mul_two' (x : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 2) x) = mulA A (ofNatA A 4) x := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

omit hPA in
private theorem twRun1_atRoot_q' {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := Turing.Machine.ListWindow.run1_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun_atRoot_q' {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have stopped : hw.atRoot qOut wl' = true := Turing.Machine.ListWindow.run_stop (transition := transition M) hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at stopped
  exact stopped.1

omit hPA in
private theorem twRun1_atGate_wl' {N : ℕ} (M : TM N) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M atGate f q wl wr = some (qOut, wl', wr')) :
    wl' = [] := by
  simpa [atGate] using (Turing.Machine.ListWindow.run1_stop (transition := transition M) hrun)

omit [L_arith.Structure A] hPA in
private theorem bitsToNat_lt_pow2 (xs : List Bool) : bitsToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem pa_pow2_ne_zero (x : A) : pow2A A x ≠ zeroA A := by
  intro hz
  have hpos := pa_pow2_pos hPA x
  rw [hz] at hpos
  exact pa_lt_irrefl hPA (zeroA A) hpos

private theorem listCodeA_inj_same_len {xs ys : List Bool} (hlen : xs.length = ys.length)
    {t₁ t₂ : A} (heq : listCodeA A xs t₁ = listCodeA A ys t₂) :
    bitsToNat xs = bitsToNat ys ∧ t₁ = t₂ := by
  unfold listCodeA at heq
  rw [← hlen] at heq
  have hne := pa_pow2_ne_zero hPA (ofNatA A xs.length)
  have hlt1 : ltA A (ofNatA A (bitsToNat xs)) (pow2A A (ofNatA A xs.length)) := by
    rw [pa_pow2_ofNat hPA]; exact (pa_ofNat_lt_iff hPA).mpr (bitsToNat_lt_pow2 xs)
  have hlt2 : ltA A (ofNatA A (bitsToNat ys)) (pow2A A (ofNatA A xs.length)) := by
    rw [pa_pow2_ofNat hPA]
    exact (pa_ofNat_lt_iff hPA).mpr (by rw [hlen]; exact bitsToNat_lt_pow2 ys)
  have heq1 : addA A (mulA A (pow2A A (ofNatA A xs.length)) t₁) (ofNatA A (bitsToNat xs)) =
      addA A (mulA A (pow2A A (ofNatA A xs.length)) t₂) (ofNatA A (bitsToNat ys)) := by
    rw [pa_add_comm hPA _ (ofNatA A (bitsToNat xs)),
      pa_add_comm hPA _ (ofNatA A (bitsToNat ys))]
    exact heq
  have hdiv1 := pa_div_eq_of_eq_mul_add hPA hne (rfl : addA A (mulA A _ t₁) _ = _) hlt1
  have hdiv2 := pa_div_eq_of_eq_mul_add hPA hne heq1 hlt2
  exact ⟨pa_ofNat_inj hPA (hdiv1.2.symm.trans hdiv2.2), hdiv1.1.symm.trans hdiv2.1⟩

private theorem pa_two_mul_inj {x y : A} (h : mulA A (ofNatA A 2) x = mulA A (ofNatA A 2) y) :
    x = y := by
  have h1 := pa_div_two_mul_add hPA false x
  have h2 := pa_div_two_mul_add hPA false y
  simp only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq', pa_zero_add hPA] at h1 h2
  rw [← h1, h, h2]

private theorem pa_even_ne_odd (x y : A) :
    mulA A (ofNatA A 2) x ≠ addA A (ofNatA A 1) (mulA A (ofNatA A 2) y) := by
  intro h
  have hm1 := pa_mod_two_mul_add hPA false x
  have hm2 := pa_mod_two_mul_add hPA true y
  simp only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq', pa_zero_add hPA] at hm1
  simp only [↓reduceIte] at hm2
  rw [h, hm2] at hm1
  exact pa_succ_ne_zero hPA (zeroA A) hm1

private theorem onesCodeA_even_inj (n : A) :
    ∀ n' x y : A,
      onesCodeA A n (mulA A (ofNatA A 2) x) = onesCodeA A n' (mulA A (ofNatA A 2) y) →
      n = n' ∧ x = y := by
  let P : A → Prop := fun k =>
    ∀ w : A,
      onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))) =
        onesCodeA A (cFstA A w) (mulA A (ofNatA A 2) (cSndA A (cSndA A w))) →
      k = cFstA A w ∧ cFstA A (cSndA A w) = cSndA A (cSndA A w)
  have hdef : Definable1 A P := by
    refine Definable1.all ?_
    have fn' : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
    have fx : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have fy : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hlhs :
      DefinableFun2 A (fun k w => onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w)))) :=
      DefinableFun2.app2 (pa_definableFun2_onesCode hPA) DefinableFun2.fst
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (DefinableFun2.comp_right fx))
    have hrhs :
      DefinableFun2 A (fun _ w => onesCodeA A (cFstA A w) (mulA A (ofNatA A 2) (cSndA A
      (cSndA A w)))) :=
      DefinableFun2.app2 (pa_definableFun2_onesCode hPA) (DefinableFun2.comp_right fn')
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (DefinableFun2.comp_right fy))
    exact (Definable2.eq_fun2 hlhs hrhs).imp
      ((Definable2.eq_fun2 DefinableFun2.fst (DefinableFun2.comp_right fn')).and
        (Definable2.of_right (Definable1.eq_funs fx fy)))
  have hall : ∀ k : A, P k := by
    refine pa_induction hPA hdef ?_ ?_
    · intro w heq
      rw [onesCodeA_zero hPA] at heq
      rcases pa_cases hPA (cFstA A w) with h0 | ⟨m', hm'⟩
      · rw [h0, onesCodeA_zero hPA] at heq
        exact ⟨h0.symm, pa_two_mul_inj hPA heq⟩
      · rw [hm', onesCodeA_succ_left hPA] at heq
        exact absurd heq (pa_even_ne_odd hPA _ _)
    · intro k ih w heq
      rw [onesCodeA_succ_left hPA] at heq
      rcases pa_cases hPA (cFstA A w) with h0 | ⟨m', hm'⟩
      · rw [h0, onesCodeA_zero hPA] at heq
        exact absurd heq.symm (pa_even_ne_odd hPA _ _)
      · rw [hm', onesCodeA_succ_left hPA] at heq
        have hinner : onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))) =
            onesCodeA A m' (mulA A (ofNatA A 2) (cSndA A (cSndA A w))) := by
          have hd1 :=
            pa_div_two_mul_add hPA true (onesCodeA A k (mulA A (ofNatA A 2) (cFstA A (cSndA A w))))
          have hd2 :=
            pa_div_two_mul_add hPA true (onesCodeA A m' (mulA A (ofNatA A 2) (cSndA A (cSndA A w))))
          simp only [↓reduceIte] at hd1 hd2
          rw [← hd1, heq, hd2]
        let w' := cPairA A m' (cSndA A w)
        have hw'1 : cFstA A w' = m' := by simp [w', cFstA, pa_cUnpair_cPair hPA]
        have hw'2 : cSndA A w' = cSndA A w := by simp [w', cSndA, pa_cUnpair_cPair hPA]
        have hres := ih w' (by simpa [hw'1, hw'2] using hinner)
        rw [hw'1, hw'2] at hres
        exact ⟨by rw [hm', hres.1], hres.2⟩
  intro n' x y heq
  let w := cPairA A n' (cPairA A x y)
  have hw := hall n w (by simpa [w, cFstA, cSndA, pa_cUnpair_cPair hPA] using heq)
  simpa [w, cFstA, cSndA, pa_cUnpair_cPair hPA] using hw

private theorem fileCodeA_inj :
    ∀ {xs ys : List A}, xs.length = ys.length →
      fileCodeA A xs (zeroA A) = fileCodeA A ys (zeroA A) → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [fileCodeA] at heq
    have h1 := onesCodeA_even_inj hPA (succA A x) (succA A y)
      (fileCodeA A xs (zeroA A)) (fileCodeA A ys (zeroA A)) heq
    have hxy : x = y := pa_succ_inj hPA h1.1
    have hxs : xs = ys := fileCodeA_inj (by simp at hlen; omega) h1.2
    rw [hxy, hxs]

private theorem frameCodeA_regs_eq {N R P : ℕ} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (ρ : List Bool)
    {s₁ s₂ : ArithRMState A R P} {n₁ n₂ : A}
    (heq : frameCodeA A hw sitePath ρ s₁ n₁ = frameCodeA A hw sitePath ρ s₂ n₂) :
    s₁.regs = s₂.regs := by
  unfold frameCodeA winCfgA at heq
  have hL := (pa_cPair_inj hPA (pa_cPair_inj hPA heq).2).1
  have hlen : (treeWinL hw.winWidth (sitePath s₁.pc)).length =
      (treeWinL hw.winWidth (sitePath s₂.pc)).length := by
    rw [treeWinL_length, treeWinL_length]
  rcases listCodeA_inj_same_len hPA hlen hL with ⟨_, hones⟩
  rw [← pa_two_mul_two' hPA, ← pa_two_mul_two' hPA] at hones
  rcases onesCodeA_even_inj hPA n₁ n₂ _ _ hones with ⟨_, h2f⟩
  have hlist : List.ofFn s₁.regs = List.ofFn s₂.regs :=
    fileCodeA_inj hPA (by simp) (pa_two_mul_inj hPA h2f)
  funext r
  have hget := congrArg (fun l => l[r.val]?) hlist
  simpa [List.getElem?_ofFn, r.isLt] using hget

/-- **Positive-step (`≥ 1` TM step) simulation of any live non-halt `ArithRMStep`** inside `A ⊨ PA`.
100% parametric (zero `decide` over concrete program sites!). -/
theorem arith_rmStep_sound_pos {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReachPos A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') := by
  have hls := hsites s.pc
  simp only [checkLiveSite, liveSuccsOk_eq, hlive, ↓reduceIte, Bool.and_eq_true] at hls
  rcases hls with ⟨hsucc, hsc⟩
  cases hprog : prog s.pc with
  | halt => exact absurd hprog hn_halt
  | jmp tgt =>
    unfold ArithRMStep at hstep
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [checkTreeSite_eq] at hsc
    simp only [hprog] at hsc
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath s.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      have hqOut := twRun1_atRoot_q' M hw f hrun
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      subst hqOut; subst hwl'; subst hwr'
      have htw := twRun1_arithReachPos hPA M
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
        (listCodeA A ρ (zeroA A)) hw.atRoot f hrun
      refine ⟨n, hsucc, ?_⟩
      simpa only [frameCodeA, winCfgA, listCodeA_append hPA] using htw
  | inc kReg nxt =>
    rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep n with
      ⟨n', hlive', hreach⟩
    have hne : frameCodeA A hw sitePath ρ s n ≠ frameCodeA A hw sitePath ρ s' n' := by
      intro heq
      have hregs := frameCodeA_regs_eq hPA hw sitePath ρ heq
      unfold ArithRMStep at hstep; simp only [hprog] at hstep; subst hstep
      have hr := congrFun hregs kReg; simp only [↓reduceIte] at hr
      have hlt : ltA A (s.regs kReg) (succA A (s.regs kReg)) :=
        ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
      rw [← hr] at hlt; exact pa_lt_irrefl hPA _ hlt
    exact ⟨n', hlive', arithReachPos_of_ne hPA hreach hne⟩
  | decNZ kReg zNxt nzNxt =>
    have hstep0 := hstep
    unfold ArithRMStep at hstep
    simp only [hprog] at hstep
    rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc_r, rfl⟩
    · -- Zero branch: `twRun1_arithReachPos` at gate entry + existing gadget & return reaches!
      have checkedRows := hw.checked M hhw
      have hchD0 := checkedRows.chainDBase
      have hdelB0 := checkedRows.delBeginOff
      have hdelB1 := checkedRows.delBeginOn
      have hdelT0 := checkedRows.delTestOff
      have hretZ0 := checkedRows.returnZeroOff
      have hretZ1 := checkedRows.returnZeroOn
      have hreadZ1 := checkedRows.readZeroOn
      have hchD_step (j : Nat) (positive : 1 ≤ j) (bounded : j ≤ R + 1) :=
        (checkedRows.chainRows j positive bounded).2.2
      simp only [hprog, Bool.and_eq_true] at hsucc
      rw [checkTreeSite_eq] at hsc
      simp only [hprog] at hsc
      rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
      cases hrunG : twRun1 M atGate f hw.root
          (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
      | none => simp [hrunG] at hsc
      | some resG =>
        rcases resG with ⟨qG, wlG, wrG⟩
        simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
        rcases hsc with ⟨⟨hqG, hbackZ⟩, _⟩
        subst hqG
        have hwlG := twRun1_atGate_wl' M f hrunG
        subst hwlG
        unfold backTo at hbackZ
        cases wrG with
        | nil => simp at hbackZ
        | cons bG rest =>
          cases bG with
          | false => simp at hbackZ
          | true =>
            dsimp only at hbackZ
            rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
            cases hrest_eq : rest with
            | nil =>
              cases f with
              | zero => simp [twRun_zero] at hbackZ
              | succ _ =>
                rw [hrest_eq] at hbackZ; rw [twRun_succ] at hbackZ
                by_cases hat : hw.atRoot hw.readZero [true] = true
                · simp [hat, frameIs, treeWinR] at hbackZ
                · simp [hat, twStep] at hbackZ
            | cons cRest rsRest =>
              rw [hrest_eq] at hrunG hbackZ
              cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
              | none => simp [hrunZ] at hbackZ
              | some resZ =>
                rcases resZ with ⟨qZ, wlZ, wrZ⟩
                have hqZ := twRun_atRoot_q' M hw f hrunZ
                simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                rcases hbackZ with ⟨hwlZ, hwrZ⟩
                subst hqZ; subst hwlZ; subst hwrZ
                let pre := regPrefixA s.regs kReg
                let post := regSuffixA s.regs kReg
                set F := fileCodeA A (List.ofFn s.regs) (zeroA A)
                set Fpost := fileCodeA A post (zeroA A)
                set Lbody := onesCodeA A n (mulA A (ofNatA A 4) F)
                set Rrho := listCodeA A ρ (zeroA A)
                set Rwin := listCodeA A (cRest :: rsRest) Rrho
                set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
                have htw_pos : ArithReachPos A M
                    (frameCodeA A hw sitePath ρ s n)
                    (cfgRC A (hw.chainD (kReg.val +
                      2)) Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin))) := by
                  have htw := twRun1_arithReachPos hPA M Lbody Rrho atGate f hrunG
                  have h1 : winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc))
                      (!((sitePath s.pc).headD false)) hw.homeGuard Lbody Rrho =
                      frameCodeA A hw sitePath ρ s n := by
                    unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
                  have h2 :
                    winCfgA A (hw.chainD (kReg.val + 2)) [] true (cRest :: rsRest) Lbody Rrho =
                      cfgRC A (hw.chainD (kReg.val +
                        2)) Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin)) := by
                    rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]; rfl
                  rwa [h1, h2] at htw
                have htop0 := (hchD_step (kReg.val + 2) (by omega) (by omega)).1
                have htop1 := (hchD_step (kReg.val + 2) (by omega) (by omega)).2
                have hscanL := arith_scanLeft_ones hPA M (hw.chainD (kReg.val + 2)) htop1 n
                  (mulA A (ofNatA A 4) F) Rwin
                have h4F :
                  mulA A (ofNatA A 4) F =
                  addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) F)) := by
                  rw [ofNat_zero_eq', pa_zero_add hPA, pa_two_mul_two' hPA]
                have hs_last : ArithStepA A M
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 4) F)
                      (onesCodeA A n (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin))))
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 2) F)
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))) := by
                  rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA, h4F]
                  simpa [ofNat_zero_eq', pa_zero_add hPA, onesCodeA_succ_left hPA] using
                    arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                      (L' := mulA A (ofNatA A 2) F) (R := onesCodeA A n Rwin) htop1
                have hfile_split : F = fileCodeA A pre (addA A (ofNatA A 1)
                    (mulA A (ofNatA A 2) (onesCodeA A (s.regs kReg)
                      (mulA A (ofNatA A 2) Fpost)))) := by
                  dsimp only [F, pre, post, Fpost]
                  rw [ofFn_splitA s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    onesCodeA_succ_left hPA]
                have hB2 : ArithStepA A M
                    (cfgRC A (hw.chainD (kReg.val + 2)) (mulA A (ofNatA A 2) F)
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))
                    (cfgRC A (hw.chainD (pre.length + 1))
                      (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                        (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost)))))
                      (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))) := by
                  rw [hfile_split]
                  have hL0 : mulA A (ofNatA A 2) (fileCodeA A pre (addA A (ofNatA A 1)
                      (mulA A (ofNatA A 2) (onesCodeA A (s.regs kReg)
                        (mulA A (ofNatA A 2) Fpost))))) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) _) :=
                        (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)) :=
                    (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  rw [hL0, hR0]
                  have hst := arithStepA_cfgRC_L hPA (b := false) (c := false) (w := false)
                    (L' := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                      (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost)))))
                    (R := onesCodeA A (succA A n) Rwin) htop0
                  have hpre_len : pre.length = kReg.val := regPrefixA_length s.regs kReg
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub] at hst
                  simpa [ofNat_zero_eq', pa_zero_add hPA, pa_two_mul_two' hPA] using hst
                have hpre_len : pre.length = kReg.val := regPrefixA_length s.regs kReg
                have hB3 := arith_chainScan hPA M hw.chainD (R + 1)
                  (fun j h1 h2 => (hchD_step j h1 h2).1) (fun j h1 h2 => (hchD_step j h1 h2).2)
                  pre (by omega) true
                  (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                  (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))
                rw [hchD0, pa_two_mul_two' hPA] at hB3
                rw [show (if true = true then 1 else 0) = 1 from rfl] at hB3
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                  rw [hz, onesCodeA_zero hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hs1 : ArithStepA A M
                      (cfgRC A hw.delBegin (mulA A (ofNatA A 2) Fpost) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Fpost (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre)))) := by
                    rw [hF0]
                    simpa [ofNat_zero_eq', pa_zero_add hPA] using
                      arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true) (L' := Fpost)
                        (R := Rpre) hdelB1
                  have hs2 : ArithStepA A M
                      (cfgRC A hw.delTest Fpost (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre))))
                      (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost) (addA A (ofNatA A 1)
                        (mulA A (ofNatA A 2) Rpre))) := by
                    have hR0 :
                      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) =
                        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2) Rpre))) :=
                      (by rw [ofNat_zero_eq', pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    rw [hR0]
                    simpa [ofNat_zero_eq', pa_zero_add hPA] using
                      arithStepA_cfgRC_R hPA (b := false) (w := false)
                        (L := Fpost) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT0
                  exact arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
                have hC2 := arith_decZeroReturn hPA M hw.retZ hw.delBegin hw.delTest hw.readZero
                  hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 pre (mulA A (ofNatA A 2) Fpost)
                  (onesCodeA A (succA A n) Rwin)
                have hfile_eq :
                  fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                  (mulA A (ofNatA A 2) Fpost))) = F := by
                  dsimp only [F, pre, post, Fpost]
                  rw [ofFn_splitA s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    hz, onesCodeA_succ_left hPA, onesCodeA_zero hPA]
                rw [hfile_eq] at hC2
                have hD := arith_scanRight_ones hPA M hw.readZero hreadZ1 (succA A n)
                  (mulA A (ofNatA A 4) F) Rwin
                have hL_eq : onesCodeA A (succA A n) (mulA A (ofNatA A 4) F) =
                    listCodeA A [true] Lbody := by
                  rw [onesCodeA_succ_left hPA, listCodeA_cons hPA, listCodeA_nil hPA]; rfl
                rw [hL_eq] at hD
                have hE := twRun_arithSound hPA M Lbody Rrho hw.atRoot f hrunZ
                rw [winCfgA_eq_cfgRC hPA] at hE
                have hE_eq :
                  winCfgA A hw.root (treeWinL hw.winWidth (sitePath zNxt))
                  (!((sitePath zNxt).headD false))
                    hw.homeGuard Lbody Rrho = frameCodeA A hw sitePath ρ ⟨zNxt, s.regs⟩ n := by
                  unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
                rw [hE_eq] at hE
                refine ⟨n, hsucc.1, ?_⟩
                exact arithReachPos_trans_right hPA htw_pos
                  (arithReach_trans hPA hscanL
                    (arithReach_trans hPA (arithReach_single hPA hs_last)
                      (arithReach_trans hPA (arithReach_single hPA hB2)
                        (arithReach_trans hPA hB3
                          (arithReach_trans hPA hC1
                            (arithReach_trans hPA hC2 (arithReach_trans hPA hD hE)))))))
    -- Nonzero branch: `s'.regs kReg ≠ s.regs kReg` implies `frameCodeA ≠ frameCodeA'`
    · rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep0
        n with
        ⟨n', hlive', hreach⟩
      have hne : frameCodeA A hw sitePath ρ s n ≠
          frameCodeA A hw sitePath ρ ⟨nzNxt, fun r => if r = kReg then r' else s.regs r⟩ n' := by
        intro heq
        have hregs := frameCodeA_regs_eq hPA hw sitePath ρ heq
        have hr := congrFun hregs kReg; simp only [↓reduceIte] at hr
        rw [hsucc_r] at hr
        have hlt : ltA A r' (succA A r') := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
        rw [hr] at hlt; exact pa_lt_irrefl hPA r' hlt
      exact ⟨n', hlive', arithReachPos_of_ne hPA hreach hne⟩

end PositiveStep

/-! ## 3. Local Definability & Backward RM Transfer Helpers -/

section BackwardRM

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

abbrev ArithRMHaltsCodeB := ArithRMHaltsCode
theorem pa_def1_arithRMHaltsCodeB {R P : ℕ} (prog : RMProg R P) :
    Definable1 A (ArithRMHaltsCodeB A prog) :=
  pa_definable1_arithRMHaltsCode hPA prog

theorem arithRMHalts_of_step_bwd {R P : ℕ} (prog : RMProg R P)
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁)
    (hh : ArithRMHalts A prog s₀) :
    ArithRMHalts A prog s₁ := by
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hp⟩
  rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
  · have hsk : s₀ = sₖ := pa_encodeRMState_inj hPA (h0.symm.trans hk)
    rw [← hsk] at hp
    have hs1 : s₁ = s₀ := by unfold ArithRMStep at hs; rw [hp] at hs; exact hs
    subst hs1
    exact arithRMHalts_refl hPA prog s₁ hp
  · -- Shift the `β`-sequence left by 1 via `pa_induction`
    have h0_lt : ltA A (zeroA A) (succA A k') :=
      (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA k')
    have hstep0 := hsteps (zeroA A) h0_lt
    rw [h0] at hstep0
    have hb1 : betaA A a b (succA A (zeroA A)) = encodeRMStateA A s₁ :=
      arithRMStepCode_det hPA hstep0 ⟨s₀, s₁, rfl, rfl, hs⟩
    have hP : Definable1 A (fun m => ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j)) := by
      let fm : A → A := cFstA A
      let fa : A → A := fun u => cFstA A (cSndA A u)
      let fb : A → A := fun u => cSndA A (cSndA A u)
      have hfm : DefinableFun1 A fm := pa_definableFun1_cFst hPA
      have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
        have heq : (fun u j => betaA A (fa u) (fb u) j) =
            fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
          funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
        rw [heq]
        exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
              (DefinableFun2.comp_left hfb)))
      have hbeta_rhs : DefinableFun1 A (fun j => betaA A a b (succA A j)) :=
        (pa_definableFun1_beta_ab hPA a b).comp DefinableFun1.succ
      exact Definable1.ex_pair hPA
        (R := fun m a' b' => ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hfm)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
    have hshift : ∀ m : A, ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j) := by
      refine pa_induction hPA hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b
          (succA A (zeroA A))) with
          ⟨a0, b0, _, h0'⟩
        exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
      · rintro m ⟨a', b', ha'⟩
        rcases pa_beta_extend hPA a' b' (succA A m) (betaA A a b (succA A (succA A m))) with
          ⟨a'', b'', hagree, hsm⟩
        refine ⟨a'', b'', fun j hj => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · exact (hagree j ((pa_lt_succ_iff_le hPA).mpr hjm)).trans (ha' j hjm)
        · exact hsm
    rcases hshift k' with ⟨a', b', ha'⟩
    refine ⟨k', a', b', sₖ, ⟨(ha' (zeroA A) (pa_zero_le hPA k')).trans hb1, fun i hi => ?_,
      (ha' k' (pa_le_refl hPA k')).trans hk⟩, hp⟩
    have hsi_le : leA A (succA A i) k' := by
      rcases hi with ⟨d, hd⟩; exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hi_le : leA A i k' := ((pa_lt_iff_le_and_ne hPA).mp hi).1
    have hsi_lt : ltA A (succA A i) (succA A k') := (pa_lt_succ_iff_le hPA).mpr hsi_le
    rw [ha' i hi_le, ha' (succA A i) hsi_le]
    exact hsteps (succA A i) hsi_lt

private theorem arithRMHalts_of_rmSteps_bwd {R P : ℕ} {prog : RMProg R P} :
    ∀ {k : ℕ} {s₁ s₂ : RMState R P},
      rmSteps prog k s₁ = some s₂ →
      ArithRMHalts A prog (ArithRMState.ofNat A s₁) →
      ArithRMHalts A prog (ArithRMState.ofNat A s₂)
  | 0, _, _, h, hh => by
    simp only [rmSteps, Option.some.injEq] at h; subst h; exact hh
  | k + 1, s₁, s₂, h, hh => by
    unfold rmSteps at h
    cases hs : rmStep prog s₁ with
    | none => simp [hs] at h
    | some sm =>
      simp only [hs] at h
      exact arithRMHalts_of_rmSteps_bwd h
        (arithRMHalts_of_step_bwd hPA prog (rmStep_arithRMStep prog hs) hh)

theorem arithRMHalts_of_rmStepsEq_bwd {R P : ℕ} {prog : RMProg R P} {k : ℕ} {s₁ s₂ : RMState R P}
    (h : ((rmSteps prog k s₁).map (rmStateEq · s₂)).getD false = true)
    (hh : ArithRMHalts A prog (ArithRMState.ofNat A s₁)) :
    ArithRMHalts A prog (ArithRMState.ofNat A s₂) := by
  cases hrs : rmSteps prog k s₁ with
  | none => simp [hrs] at h
  | some sm =>
    simp only [hrs, Option.map_some, Option.getD_some] at h
    rw [eq_of_rmStateEq h] at hrs
    exact arithRMHalts_of_rmSteps_bwd hPA hrs hh

/-- Backward bypass theorem: if the inlined program `prog'` halts from `s₀`, so does `prog`. -/
theorem arithRMHalts_bypass_bwd {R P : ℕ} (prog prog' : RMProg R P)
    (hb : ∀ pc : Fin P, isBypassStep prog prog' pc = true) (s₀ : ArithRMState A R P)
    (hh : ArithRMHalts A prog' s₀) :
    ArithRMHalts A prog s₀ := by
  have hb' : ∀ pc : Fin P, prog' pc = prog pc ∨
      ∃ i : Fin P, prog pc = .jmp i ∧ prog' pc = prog i := by
    intro pc
    have hpc := hb pc
    unfold isBypassStep at hpc
    simp only [Bool.or_eq_true, beq_iff_eq] at hpc
    rcases hpc with hEq | hJmp
    · exact Or.inl hEq
    · right
      cases hp : prog pc with
      | jmp i =>
        simp only [hp] at hJmp
        cases hi : prog i with
        | jmp _ => simp [hi] at hJmp
        | inc _ _ | decNZ _ _ _ | halt =>
          simp only [hi, beq_iff_eq] at hJmp
          exact ⟨i, rfl, hJmp.trans hi.symm⟩
      | inc _ _ | decNZ _ _ _ | halt => simp [hp] at hJmp
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let P_bp : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cSndA A w →
      ArithRMHaltsCodeB A prog (cSndA A w)
  have hP_def : Definable1 A P_bp := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (pa_definableFun1_beta_ab hPA a b).comp fi
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cSndA A w) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCodeB A prog (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_def1_arithRMHaltsCodeB hPA prog) fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_bp d := by
    refine pa_induction hPA hP_def ?_ ?_
    · intro w hi hbw
      have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hi
      rw [hik, hk] at hbw
      rw [← hbw]
      rcases hb' sₖ.pc with hEq | ⟨j, hjmp, hbp⟩
      · exact ⟨sₖ, rfl, arithRMHalts_refl hPA prog sₖ (hEq.symm.trans hhalt)⟩
      · have hsj : ArithRMStep A prog sₖ ⟨j, sₖ.regs⟩ := by unfold ArithRMStep; rw [hjmp]
        exact ⟨sₖ, rfl, arithRMHalts_of_step hPA prog hsj
          (arithRMHalts_refl hPA prog ⟨j, sₖ.regs⟩ (hbp.symm.trans hhalt))⟩
    · intro d ih w hid hbw
      have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [pa_add_succ hPA] using hid⟩
      rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
      have hu_eq : cSndA A w = encodeRMStateA A s₁ := hbw.symm.trans h1
      rw [hu_eq]
      let w' := cPairA A (succA A (cFstA A w)) (encodeRMStateA A s₂)
      have hid' : addA A (cFstA A w') d = k := by
        simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
      have hbw' : betaA A a b (cFstA A w') = cSndA A w' := by
        simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
      rcases ih w' hid' hbw' with ⟨s₂', hs2eq, hh2⟩
      simp only [w', cSndA, pa_cUnpair_cPair hPA] at hs2eq
      rw [← pa_encodeRMState_inj hPA hs2eq] at hh2
      rcases hb' s₁.pc with hEq | ⟨j, hjmp, hbp⟩
      · have hst_p : ArithRMStep A prog s₁ s₂ := by unfold ArithRMStep at hst12 ⊢; rwa [← hEq]
        exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog hst_p hh2⟩
      · have hs1j : ArithRMStep A prog s₁ ⟨j, s₁.regs⟩ := by unfold ArithRMStep; rw [hjmp]
        cases hpj : prog j with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog hs1j
            (arithRMHalts_refl hPA prog ⟨j, s₁.regs⟩ hpj)⟩
        | _ =>
          have hsj2 : ArithRMStep A prog ⟨j, s₁.regs⟩ s₂ := by
            unfold ArithRMStep at hst12 ⊢
            dsimp only
            rw [hbp, hpj] at hst12
            rw [hpj]
            exact hst12
          exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog hs1j
            (arithRMHalts_of_step hPA prog hsj2 hh2)⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  rcases hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h0) with ⟨s0', hs0eq, hh0⟩
  simp only [w0, cSndA, pa_cUnpair_cPair hPA] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

end BackwardRM

/-! ## 4. Main Arithmetic VM Soundness Theorem (`A ⊨ sigma1Halts recordMachine → ArithRMHalts`) -/

section MainVMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_defFun1_fileCode_mapB {R : ℕ} (fs : List (Fin R))
    (g : Fin R → A → A) (hg : ∀ r : Fin R, DefinableFun1 A (g r)) :
    DefinableFun1 A (fun u => fileCodeA A (fs.map (fun r => g r u)) (zeroA A)) := by
  induction fs with
  | nil => simp only [List.map_nil, fileCodeA]; exact DefinableFun1.const (zeroA A)
  | cons r rs ih =>
    simp only [List.map_cons, fileCodeA]
    exact DefinableFun1.app2 (pa_definableFun2_onesCode hPA)
      (DefinableFun1.succ.comp (hg r))
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 2)) ih)

private theorem arithRMStep_exists {R P : ℕ} (prog : RMProg R P) (s : ArithRMState A R P) :
    ∃ s' : ArithRMState A R P, ArithRMStep A prog s s' := by
  unfold ArithRMStep
  cases prog s.pc with
  | halt => exact ⟨s, rfl⟩
  | jmp tgt => exact ⟨⟨tgt, s.regs⟩, rfl⟩
  | inc k nxt => exact ⟨⟨nxt, fun r => if r = k then succA A (s.regs k) else s.regs r⟩, rfl⟩
  | decNZ k zNxt nzNxt =>
    rcases pa_cases hPA (s.regs k) with hz | ⟨r', hsucc⟩
    · exact ⟨⟨zNxt, s.regs⟩, Or.inl ⟨hz, rfl⟩⟩
    · exact ⟨⟨nzNxt, fun r => if r = k then r' else s.regs r⟩, Or.inr ⟨r', hsucc, rfl⟩⟩

/-- Parametric backward contextual DAG VM soundness inside any `A ⊨ PA`:
if `M` halts from `frameCodeA A hw sitePath ρ s₀ n₀`, then `prog` halts from `s₀`. -/
theorem arith_rmHalts_of_haltsFrom {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hhalts : ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀)) :
    ArithRMHalts A prog s₀ := by
  rcases hhalts with ⟨z_halt, ⟨k, a, b, hhalt_tr⟩, hq_halt⟩
  let FrameRel : A → A → Prop := fun u z =>
    ∃ (s : ArithRMState A R P) (n : A),
      live s.pc = true ∧ u = encodeRMStateA A s ∧ z = frameCodeA A hw sitePath ρ s n
  have hFrameRel_def : Definable2 A FrameRel := by
    let gReg : Fin R → A → A := fun r u => unpackFinA A R (cSndA A u) r
    have hgReg : ∀ r : Fin R, DefinableFun1 A (gReg r) := fun r =>
      (pa_definableFun1_unpackFinA hPA r).comp (pa_definableFun1_cSnd hPA)
    have hfile := pa_defFun1_fileCode_mapB hPA (List.finRange R) gReg hgReg
    let winTerm : Fin P → A → A → A := fun pc u n =>
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc))
        (!((sitePath pc).headD false)) (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4)
          (fileCodeA A ((List.finRange R).map (fun r => gReg r u)) (zeroA A))))
        (zeroA A)
    have hwinTerm : ∀ pc : Fin P, DefinableFun2 A (winTerm pc) := fun pc => by
      dsimp only [winTerm]; unfold winCfgA
      exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.const (ofNatA A (hw.root.val + 1)))
        (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
          (DefinableFun2.app2 DefinableFun2.add
            (DefinableFun2.const (ofNatA A (bitsToNat (treeWinL hw.winWidth (sitePath pc)))))
            (DefinableFun2.app2 DefinableFun2.mul
              (DefinableFun2.const (pow2A A (ofNatA A (treeWinL hw.winWidth (sitePath pc)).length)))
              (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
                DefinableFun2.snd
                (DefinableFun2.app2 DefinableFun2.mul
                  (DefinableFun2.const (ofNatA A 4))
                  (DefinableFun2.comp_left hfile)))))
          (DefinableFun2.const (cPairA A (ofNatA A (if !((sitePath pc).headD false) then 1 else 0))
            (listCodeA A (hw.homeGuard ++ ρ) (zeroA A)))))
    let livePCs : List (Fin P) := (List.finRange P).filter live
    have hchar : ∀ u z : A, FrameRel u z ↔
        iterSndA A R (cSndA A u) = zeroA A ∧
        ∃ pc ∈ livePCs, cFstA A u = ofNatA A pc.val ∧ ∃ n : A, z = winTerm pc u n := by
      intro u z
      constructor
      · rintro ⟨s, n, hlive, rfl, rfl⟩
        have hs := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s)).mp ⟨s, rfl⟩
        refine ⟨hs.2, s.pc, by simp [livePCs, hlive],
          by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA], n, ?_⟩
        simp only [winTerm, frameCodeA, winCfgA, listCodeA, List.ofFn_eq_map, gReg,
          encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      · rintro ⟨hsnd, pc, hmem, hpc, n, rfl⟩
        have hlive : live pc = true := by
          simp only [livePCs, List.mem_filter, List.mem_finRange, true_and] at hmem; exact hmem
        have hpack := (pa_packFinA_unpackFinA_iff hPA (cSndA A u)).mpr hsnd
        let s : ArithRMState A R P := ⟨pc, fun r => unpackFinA A R (cSndA A u) r⟩
        refine ⟨s, n, hlive, ?_, ?_⟩
        · unfold encodeRMStateA; rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]
        · simp only [winTerm, frameCodeA, winCfgA, listCodeA, List.ofFn_eq_map, gReg, s]
    refine Definable2.equiv (fun u z => hchar u z) ?_
    refine (Definable2.of_left (Definable1.eq_const_right
        ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA)))).and
      (definable2_exists_mem livePCs (fun pc _ => ?_))
    refine (Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))).and
      (Definable2.of_pair hPA (Definable1.ex ?_))
    exact Definable2.eq_fun2
      (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
      (DefinableFun2.app2 (g := winTerm pc) (hwinTerm pc)
        (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
        DefinableFun2.snd)
  let P_sound : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k →
      FrameRel (cSndA A w) (betaA A a b (cFstA A w)) →
      ArithRMHaltsCodeB A prog (cSndA A w)
  have hP_def : Definable1 A P_sound := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (pa_definableFun1_beta_ab hPA a b).comp fi
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => FrameRel (cSndA A w) (betaA A a b (cFstA A w))) :=
      Definable2.of_right (Definable1.comp2 hFrameRel_def fu hbeta1)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCodeB A prog (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_def1_arithRMHaltsCodeB hPA prog) fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_sound d := by
    refine pa_strong_induction hPA hP_def ?_
    rintro d ih w hid ⟨s, n, hlive, hu_eq, hz_eq⟩
    rw [hu_eq]
    by_cases hhp : prog s.pc = .halt
    · exact ⟨s, rfl, arithRMHalts_refl hPA prog s hhp⟩
    · rcases arithRMStep_exists hPA prog s with ⟨s', hstep⟩
      rcases arith_rmStep_sound_pos hPA M hw f prog sitePath live ρ
          hhw hsites hlive hhp hstep n with ⟨n', hlive', hreach⟩
      rw [← hz_eq] at hreach
      have hz'_live : cFstA A (frameCodeA A hw sitePath ρ s' n') ≠ zeroA A := by
        unfold frameCodeA winCfgA
        simp only [cFstA, pa_cUnpair_cPair hPA]
        exact pa_ofNat_succ_ne_zero hPA hw.root.val
      rcases arithReachesA_advance_pos hPA hhalt_tr hq_halt hid hreach hz'_live with
        ⟨m, d', hid', hbm, hd'_lt⟩
      let w' := cPairA A (addA A (cFstA A w) m) (encodeRMStateA A s')
      have hw'1 : cFstA A w' = addA A (cFstA A w) m := by simp [w', cFstA, pa_cUnpair_cPair hPA]
      have hw'2 : cSndA A w' = encodeRMStateA A s' := by simp [w', cSndA, pa_cUnpair_cPair hPA]
      rcases ih d' hd'_lt w' (by rwa [hw'1])
        (by rw [hw'1, hw'2]; exact ⟨s', n', hlive', rfl, hbm⟩) with
        ⟨s'', hs''_eq, hh'⟩
      rw [hw'2] at hs''_eq
      rw [← pa_encodeRMState_inj hPA hs''_eq] at hh'
      exact ⟨s, rfl, arithRMHalts_of_step hPA prog hstep hh'⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  have hw0_1 : cFstA A w0 = zeroA A := by simp [w0, cFstA, pa_cUnpair_cPair hPA]
  have hw0_2 : cSndA A w0 = encodeRMStateA A s₀ := by simp [w0, cSndA, pa_cUnpair_cPair hPA]
  rcases hall k w0 (by rw [hw0_1, pa_zero_add hPA])
      (by rw [hw0_1, hw0_2, hhalt_tr.1]; exact ⟨s₀, n₀, hstart, rfl, rfl⟩) with ⟨s0', hs0eq, hh0⟩
  rw [hw0_2] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

/-- Backward `ArithHaltsFrom` along any `ArithReach` to a non-halted configuration. -/
theorem arithHaltsFrom_of_reach_bwd {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hreach : ArithReach A M z₀ z₁) (hz1_live : cFstA A z₁ ≠ zeroA A)
    (hh : ArithHaltsFrom A M z₀) :
    ArithHaltsFrom A M z₁ := by
  rcases hh with ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have hreach' : ArithReach A M (betaA A a b (zeroA A)) z₁ := by rwa [htr.1]
  rcases arithReachesA_advance_nonhalted hPA htr hq_halt (pa_zero_add hPA k) hreach' hz1_live with
    ⟨m, d, _, hmd_k, hbm, _⟩
  rw [pa_zero_add hPA] at hmd_k hbm
  -- Extract the suffix `[m .. m+d]` of `beta a b` via `pa_induction`
  have hP : Definable1 A (fun t => ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j)) := by
    let ft : A → A := cFstA A
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
      have heq : (fun u j => betaA A (fa u) (fb u) j) =
          fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
        funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have hbeta_rhs : DefinableFun1 A (fun j => betaA A a b (addA A m j)) :=
      (pa_definableFun1_beta_ab hPA a b).comp (DefinableFun1.add_left m)
    exact Definable1.ex_pair hPA
      (R := fun t a' b' => ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j))
      (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
        (DefinableFun2.comp_left hft)).imp
        (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
  have hshift : ∀ t : A, ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j) := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b
        (addA A m (zeroA A))) with
        ⟨a0, b0, _, h0'⟩
      exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
    · rintro t ⟨a', b', ha'⟩
      rcases pa_beta_extend hPA a' b' (succA A t) (betaA A a b (addA A m (succA A t))) with
        ⟨a'', b'', hag, hst⟩
      refine ⟨a'', b'', fun j hj => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjt | rfl
      · exact (hag j ((pa_lt_succ_iff_le hPA).mpr hjt)).trans (ha' j hjt)
      · exact hst
  rcases hshift d with ⟨a', b', ha'⟩
  refine ⟨z_halt, ⟨d, a', b', ?_, ?_, ?_⟩, hq_halt⟩
  · rw [ha' (zeroA A) (pa_zero_le hPA d), pa_add_zero hPA, hbm]
  · intro j hj
    have hj_le : leA A j d := ((pa_lt_iff_le_and_ne hPA).mp hj).1
    have hsj_le : leA A (succA A j) d := by
      rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hmj_lt : ltA A (addA A m j) k := by
      rcases hj with ⟨r, hr⟩
      exact ⟨r, by rw [← hmd_k, ← hr, pa_add_assoc hPA]⟩
    rw [ha' j hj_le, ha' (succA A j) hsj_le, pa_add_succ hPA]
    exact htr.2.1 (addA A m j) hmj_lt
  · rw [ha' d (pa_le_refl hPA d), hmd_k, htr.2.2]

/-- A halting history yields a register-program halting history from the bootstrap state. -/
theorem inlineHalts_of_sigma1Halts (hsig : A ⊨ sigma1Halts candidate) :
    ArithRMHalts A program (ArithRMState.ofNat A bootState) := by
  rcases (realize_sigma1Halts hPA candidate).mp hsig with ⟨k, a, b, z_halt, htr, hq_halt⟩
  have start : ArithHaltsFrom A candidate (initZConfigA A) :=
    ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have reach : ArithReach A candidate (initZConfigA A)
      (frameCodeA A hardware path [] (ArithRMState.ofNat A bootState) (ofNatA A 0)) := by
    rw [← frameCodeA_ofNat hPA hardware path (-8) [] bootState 0]
    exact ArithBoot.recordMachine_boot_arithA hPA
  have live : cFstA A (frameCodeA A hardware path [] (ArithRMState.ofNat A bootState)
      (ofNatA A 0)) ≠ zeroA A := by
    unfold frameCodeA winCfgA
    simp only [cFstA, pa_cUnpair_cPair hPA]
    exact pa_ofNat_succ_ne_zero hPA hardware.root.val
  exact arith_rmHalts_of_haltsFrom hPA candidate hardware 169 program path liveRegisterSite []
    arithmetic_valid decoder_valid (ArithRMState.ofNat A bootState) rfl (ofNatA A 0)
    (arithHaltsFrom_of_reach_bwd hPA reach live start)

/-- Reflection of a candidate halting history to its canonical logical register program. -/
theorem zf171_rmHalts_of_sigma1Halts (hsig : A ⊨ sigma1Halts candidate) :
    ArithRMHalts A logicalRegisterProgram (arithRecordCanonicalState A) := by
  have back : ArithRMHalts A program (ArithRMState.ofNat A bootState) →
      ArithRMHalts A program (ArithRMState.ofNat A physicalCanonical) :=
    lift_boot_segments
      (Q := fun st => ArithRMHalts A program (ArithRMState.ofNat A st) →
        ArithRMHalts A program (ArithRMState.ofNat A physicalCanonical))
      (fun h hq hh => hq (arithRMHalts_of_rmStepsEq_bwd hPA h hh)) id
  have physical := arithRMHalts_bypass_bwd hPA physicalRegisterProgram inlineRegisterProgram recordBypass_valid _
    (back (inlineHalts_of_sigma1Halts hPA hsig))
  have perm := (arithRMHalts_congr_prog physicalRegisterProgram
    (fun pc => mapRMInstr physicalRegister (logicalRegisterProgram pc)) recordPermProg_eq _).mp physical
  exact (arithRMHalts_perm_iff hPA physicalRegister logicalRegister
    registerPermutation_left_inv registerPermutation_right_inv logicalRegisterProgram _).mp perm

end MainVMSoundness

end ZfcIndependentTm.Sigma1
