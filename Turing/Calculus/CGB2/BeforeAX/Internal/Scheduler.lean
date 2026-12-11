/- Scheduler arithmetic adapted from Cryptids CProofArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0. -/
module
public import Turing.Calculus.CGB2.BeforeAX.Internal.SchedulerBase
@[expose] public section
set_option maxHeartbeats 800000

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

theorem haltsFrom_defined {fst0 : A → A} (hfst0 : DefinableFun1 A fst0) :
    Definable1 A (fun x => ∃ k a b stₖ,
      Reaches E k a b (decodeCStoreA A (fst0 x)) stₖ ∧ enumStep E stₖ = none) := by
  have hx := pa_definableFun1_cFst hPA
  have hkp := pa_definableFun1_cSnd hPA
  have hk := fst_defined hPA hkp
  have ha := fst_defined hPA (snd_defined hPA hkp)
  have hb :=
    fst_defined hPA (snd_defined hPA (snd_defined hPA hkp))
  have hstk :=
    snd_defined hPA (snd_defined hPA (snd_defined hPA hkp))
  have hex := pa_definable1_ex hPA
    (R := fun x p =>
      Reaches E (cFstA A p) (cFstA A (cSndA A p))
        (cFstA A (cSndA A (cSndA A p)))
        (decodeCStoreA A (fst0 x))
        (decodeCStoreA A (cSndA A (cSndA A (cSndA A p)))) ∧
      enumStep E (decodeCStoreA A (cSndA A (cSndA A (cSndA A p)))) = none)
    ((reaches_defined hPA hk ha hb (hfst0.comp hx) hstk).and
      (enumNone_defined hPA hstk))
  refine Definable1.equiv (fun x => ?_) hex
  constructor
  · rintro ⟨k, a, b, stₖ, hr, hn⟩
    refine ⟨cPairA A k (cPairA A a (cPairA A b (encodeCStoreA A stₖ))), ?_⟩
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCStoreA_encode hPA]
    exact ⟨hr, hn⟩
  · rintro ⟨p, hr, hn⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
      decodeCStoreA A (cSndA A (cSndA A (cSndA A p))), hr, hn⟩

/-- Any positive pointer `pl` strictly decreases until either halting or reaching `pl = 0`. -/
theorem drain_pl :
    ∀ (pl : A) (np : A) (m : CMemA A),
      (∃ k a b stₖ, Reaches E k a b ⟨np, pl, m⟩ stₖ ∧ enumStep E stₖ = none) ∨
      (∃ k a b : A, ∃ m' : CMemA A, Reaches E k a b ⟨np, pl, m⟩ ⟨np, zeroA A, m'⟩) := by
  have hP : Definable1 A (fun pl => ∀ np zm : A,
      (∃ k a b stₖ, Reaches E k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm))) stₖ ∧ enumStep E stₖ = none) ∨
      (∃ k a b zm' : A, Reaches E k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm)))
        (decodeCStoreA A (cPairA A np (cPairA A (zeroA A) zm'))))) := by
    refine Definable1.all_pair hPA ?_
    have hpl := pa_definableFun1_cFst hPA
    have hnp := fst_defined hPA (snd_defined hPA DefinableFun1.id)
    have hzm := snd_defined hPA (snd_defined hPA DefinableFun1.id)
    have hst0 := pair_defined hPA hnp (pair_defined hPA hpl hzm)
    have hL := haltsFrom_defined hPA (E := E) hst0
    have hpx := pa_definableFun1_cFst hPA
    have hpkp := pa_definableFun1_cSnd hPA
    have hk := fst_defined hPA hpkp
    have ha := fst_defined hPA (snd_defined hPA hpkp)
    have hb :=
      fst_defined hPA (snd_defined hPA
      (snd_defined hPA hpkp))
    have hzm' :=
      snd_defined hPA (snd_defined hPA
      (snd_defined hPA hpkp))
    have hstk := pair_defined hPA (hnp.comp hpx)
      (pair_defined hPA (DefinableFun1.const (zeroA A)) hzm')
    have hR := pa_definable1_ex hPA
      (R := fun x p => Reaches E (cFstA A p) (cFstA A (cSndA A p))
        (cFstA A (cSndA A (cSndA A p)))
        (decodeCStoreA A (cPairA A (cFstA A (cSndA A x)) (cPairA A (cFstA A x) (cSndA A
          (cSndA A x)))))
        (decodeCStoreA A (cPairA A (cFstA A (cSndA A x))
          (cPairA A (zeroA A) (cSndA A (cSndA A (cSndA A p)))))))
      (reaches_defined hPA hk ha hb (hst0.comp hpx) hstk)
    have hR' : Definable1 A (fun x => ∃ k a b zm' : A,
        Reaches E k a b
          (decodeCStoreA A (cPairA A (cFstA A (cSndA A x)) (cPairA A (cFstA A x)
            (cSndA A (cSndA A x)))))
          (decodeCStoreA A (cPairA A (cFstA A (cSndA A x)) (cPairA A (zeroA A) zm')))) := by
      refine Definable1.equiv (fun x => ?_) hR
      constructor
      · rintro ⟨k, a, b, zm', hr⟩
        refine ⟨cPairA A k (cPairA A a (cPairA A b zm')), ?_⟩
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
        exact hr
      · rintro ⟨p, hr⟩
        exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
          cSndA A (cSndA A (cSndA A p)), hr⟩
    exact hL.or hR'
  have hall : ∀ (pl np zm : A),
      (∃ k a b stₖ, Reaches E k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm))) stₖ ∧ enumStep E stₖ = none) ∨
      (∃ k a b zm' : A, Reaches E k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm)))
        (decodeCStoreA A (cPairA A np (cPairA A (zeroA A) zm')))) := by
    refine pa_strong_induction hPA hP ?_
    intro pl ih np zm
    set m := decodeCMemA A zm
    have hst_eq : decodeCStoreA A (cPairA A np (cPairA A pl zm)) = ⟨np, pl, m⟩ := by
      simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA, m]
    rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
    · right
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeCStoreA A ⟨np, zeroA A, m⟩) with ⟨a, b, _, h0⟩
      refine ⟨zeroA A, a, b, encodeCMemA A m, ?_⟩
      rw [hst_eq]
      refine ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), ?_⟩
      simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
        pa_decodeCMemA_encode hPA] using h0
    · have hp1 : succA A p ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero p
      have hsub : subA A (succA A p) (ofNatA A 1) = p := sub_succ_one hPA p
      cases hc : stepPl E p m with
      | none =>
        left
        rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
            (encodeCStoreA A ⟨np, succA A p, m⟩) with ⟨a, b, _, h0⟩
        refine ⟨zeroA A, a, b, ⟨np, succA A p, m⟩, ?_, ?_⟩
        · rw [hst_eq]; exact ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
        · simp [enumStep, hp1, hsub, hc]
      | some res =>
        rcases res with ⟨pl', mem'⟩
        have hstep : enumStep E ⟨np, succA A p, m⟩ =
            some ⟨np, pl', mem'⟩ := by
          simp [enumStep, hp1, hsub, hc]
        rcases enum_single hPA hstep with ⟨a₁, b₁, hr1⟩
        have hlt_pl : ltA A pl' (succA A p) :=
          (pa_lt_succ_iff_le hPA).mpr (stepPl_le hPA hc)
        rcases ih pl' hlt_pl np (encodeCMemA A mem') with
          ⟨k₂, a₂, b₂, stₖ, hr2, hn⟩ | ⟨k₂, a₂, b₂, zm', hr2⟩
        · left
          have hr2' : Reaches E k₂ a₂ b₂ ⟨np, pl', mem'⟩ stₖ := by
            simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
              pa_decodeCMemA_encode hPA] using hr2
          rcases enum_trans hPA hr1 hr2' with ⟨a, b, hr⟩
          rw [hst_eq]
          exact ⟨addA A (ofNatA A 1) k₂, a, b, stₖ, hr, hn⟩
        · right
          have hr2' : Reaches E k₂ a₂ b₂ ⟨np, pl', mem'⟩
              (decodeCStoreA A (cPairA A np (cPairA A (zeroA A) zm'))) := by
            simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
              pa_decodeCMemA_encode hPA] using hr2
          rcases enum_trans hPA hr1 hr2' with ⟨a, b, hr⟩
          rw [hst_eq]
          exact ⟨addA A (ofNatA A 1) k₂, a, b, zm', hr⟩
  intro pl np m
  rcases hall pl np (encodeCMemA A m) with hhalt | ⟨k, a, b, zm', hr⟩
  · left
    simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
      pa_decodeCMemA_encode hPA] using hhalt
  · right
    refine ⟨k, a, b, decodeCMemA A zm', ?_⟩
    simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
      pa_decodeCMemA_encode hPA] using hr

/-- Starting from `cInitStoreA A`, for every target candidate `N ≥ 2`, either the search halts
earlier or reaches candidate `N` with `pl = 0`. -/
theorem reaches_or_halts (N : A) (hN : leA A (ofNatA A 2) N) :
    Halts E ∨
    ∃ (k a b : A) (m : CMemA A), Reaches E k a b (cInitStoreA A) ⟨N, zeroA A, m⟩ := by
  have hP : Definable1 A (fun d => Halts E ∨
      ∃ k a b zm : A, Reaches E k a b (cInitStoreA A)
        (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm)))) := by
    have hc := Definable1.const (A := A) (Halts E)
    have hpx := pa_definableFun1_cFst hPA
    have hpkp := pa_definableFun1_cSnd hPA
    have hk := fst_defined hPA hpkp
    have ha := fst_defined hPA (snd_defined hPA hpkp)
    have hb :=
      fst_defined hPA (snd_defined hPA
      (snd_defined hPA hpkp))
    have hzm :=
      snd_defined hPA (snd_defined hPA
      (snd_defined hPA hpkp))
    have hstk := pair_defined hPA
      (add_defined (DefinableFun1.const (ofNatA A 2)) hpx)
      (pair_defined hPA (DefinableFun1.const (zeroA A)) hzm)
    have hex := pa_definable1_ex hPA
      (R := fun d p => Reaches E (cFstA A p) (cFstA A (cSndA A p))
        (cFstA A (cSndA A (cSndA A p)))
        (decodeCStoreA A (encodeCStoreA A (cInitStoreA A)))
        (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d)
          (cPairA A (zeroA A) (cSndA A (cSndA A (cSndA A p)))))))
      (reaches_defined hPA hk ha hb
        (DefinableFun1.const (encodeCStoreA A (cInitStoreA A))) hstk)
    have hr : Definable1 A (fun d => ∃ k a b zm : A,
        Reaches E k a b (cInitStoreA A)
          (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm)))) := by
      refine Definable1.equiv (fun d => ?_) hex
      constructor
      · rintro ⟨k, a, b, zm, h⟩
        refine ⟨cPairA A k (cPairA A a (cPairA A b zm)), ?_⟩
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCStoreA_encode hPA]
        exact h
      · rintro ⟨p, h⟩
        refine ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
          cSndA A (cSndA A (cSndA A p)), ?_⟩
        simpa only [pa_decodeCStoreA_encode hPA] using h
    exact hc.or hr
  have hall : ∀ d : A,
      Halts E ∨
      ∃ k a b zm : A, Reaches E k a b (cInitStoreA A)
        (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm))) := by
    refine pa_induction hPA hP ?_ ?_
    · right
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeCStoreA A (cInitStoreA A)) with ⟨a, b, _, h0⟩
      refine ⟨zeroA A, a, b, zeroA A, ?_⟩
      have h00 : cPairA A (zeroA A) (zeroA A) = zeroA A := (pa_cPair_eq_zero_iff hPA _ _).mpr ⟨rfl,
        rfl⟩
      have h0u : cUnpairA A (zeroA A) = (zeroA A, zeroA A) := by
        conv_lhs => rw [← h00]
        rw [pa_cUnpair_cPair hPA]
      have hst :
        decodeCStoreA A (cPairA A (addA A (ofNatA A 2) (zeroA A)) (cPairA A (zeroA A) (zeroA A))) =
          cInitStoreA A := by
        simp only [decodeCStoreA, decodeCMemA, cInitStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
          (basicLaws_of_model hPA).add_zero, h0u]
      rw [hst]
      exact ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
    · intro d ih
      rcases ih with hhalt | ⟨k₁, a₁, b₁, zm₁, hr1⟩
      · exact Or.inl hhalt
      · set m₁ := decodeCMemA A zm₁
        have hst1 : decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm₁)) =
            ⟨addA A (ofNatA A 2) d, zeroA A, m₁⟩ := by
          simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA, m₁]
        rw [hst1] at hr1
        set n := addA A (ofNatA A 2) d
        cases hc : stepPl E (pairC A (zeroA A) n) m₁ with
        | none =>
          left
          refine ⟨k₁, a₁, b₁, ⟨n, zeroA A, m₁⟩, hr1, ?_⟩
          simp [enumStep, hc]
        | some res =>
          rcases res with ⟨pl₁, mem₁⟩
          have hstep : enumStep E ⟨n, zeroA A, m₁⟩ =
              some ⟨succA A n, pl₁, mem₁⟩ := by
            simp [enumStep, hc]
          rcases enum_single hPA hstep with ⟨a₂, b₂, hr2⟩
          rcases drain_pl hPA pl₁ (succA A n) mem₁ with
            ⟨k₃, a₃, b₃, stₖ, hr3, hn3⟩ | ⟨k₃, a₃, b₃, m₂, hr3⟩
          · left
            rcases enum_trans hPA hr1 hr2 with ⟨a12, b12, hr12⟩
            rcases enum_trans hPA hr12 hr3 with ⟨a, b, hr⟩
            exact ⟨addA A (addA A k₁ (ofNatA A 1)) k₃, a, b, stₖ, hr, hn3⟩
          · right
            rcases enum_trans hPA hr1 hr2 with ⟨a12, b12, hr12⟩
            rcases enum_trans hPA hr12 hr3 with ⟨a, b, hr⟩
            refine ⟨addA A (addA A k₁ (ofNatA A 1)) k₃, a, b, encodeCMemA A m₂, ?_⟩
            have hst_succ : decodeCStoreA A (cPairA A (addA A (ofNatA A 2) (succA A d))
                (cPairA A (zeroA A) (encodeCMemA A m₂))) = ⟨succA A n, zeroA A, m₂⟩ := by
              simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
                pa_decodeCMemA_encode hPA,
                (basicLaws_of_model hPA).add_succ, n]
            rw [hst_succ]
            exact hr
  rcases hN with ⟨d, rfl⟩
  rcases hall d with hhalt | ⟨k, a, b, zm, hr⟩
  · exact Or.inl hhalt
  · right
    refine ⟨k, a, b, decodeCMemA A zm, ?_⟩
    simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA] using hr


/-- Convert a `TailReaches` trace into an `ArithCEnumReaches` trace keeping `np` constant. -/
theorem enum_of_tail {k a b t₀ m₀ tₖ mₖ : A}
    (htr : TailReaches E k a b t₀ m₀ tₖ mₖ) (np : A) :
    ∃ a' b' : A, Reaches E k a' b' ⟨np, t₀, decodeCMemA A m₀⟩ ⟨np, tₖ,
      decodeCMemA A mₖ⟩ := by
  let st0Enc := encodeCStoreA A ⟨np, t₀, decodeCMemA A m₀⟩
  have hP : Definable1 A (fun j => leA A j k → ∃ a' b' : A,
      Reaches E j a' b'
        (decodeCStoreA A st0Enc)
        (decodeCStoreA A (cPairA A np (betaA A a b j)))) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpp := pa_definableFun1_cSnd hPA
    have hpa' := fst_defined hPA hpp
    have hpb' := snd_defined hPA hpp
    have hb_orig := pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) hpx
    have hstk := pair_defined hPA (DefinableFun1.const np) hb_orig
    have hex := pa_definable1_ex hPA
      (R := fun j p => Reaches E j (cFstA A p) (cSndA A p)
        (decodeCStoreA A st0Enc)
        (decodeCStoreA A (cPairA A np (betaA A a b j))))
      (reaches_defined hPA hpx hpa' hpb' (DefinableFun1.const st0Enc) hstk)
    have hex' : Definable1 A (fun j => ∃ a' b' : A,
        Reaches E j a' b'
          (decodeCStoreA A st0Enc)
          (decodeCStoreA A (cPairA A np (betaA A a b j)))) := by
      refine Definable1.equiv (fun j => ?_) hex
      constructor
      · rintro ⟨a', b', hr⟩
        exact ⟨cPairA A a' b', by simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hr⟩
      · rintro ⟨p, hr⟩
        exact ⟨cFstA A p, cSndA A p, hr⟩
    exact (Definable1.le_funs DefinableFun1.id (DefinableFun1.const k)).imp hex'
  have hall : ∀ j : A, leA A j k → ∃ a' b' : A,
      Reaches E j a' b'
        (decodeCStoreA A st0Enc)
        (decodeCStoreA A (cPairA A np (betaA A a b j))) := by
    refine pa_induction hPA hP ?_ ?_
    · intro _
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) st0Enc with ⟨a', b', _, h0⟩
      refine ⟨a', b', ?_, fun i hi => False.elim (pa_not_lt_zero hPA i hi), ?_⟩
      · simpa only [pa_encodeCStoreA_decode hPA] using h0
      · rw [h0, htr.1]
        simp only [st0Enc, encodeCStoreA, encodeCMemA, decodeCStoreA, decodeCMemA, cFstA, cSndA,
          pa_cUnpair_cPair hPA]
    · intro j ih hsj_le
      have hj_lt : ltA A j k := by
        rcases hsj_le with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
      have hj_le : leA A j k := ((pa_lt_iff_le_and_ne hPA).mp hj_lt).1
      rcases ih hj_le with ⟨a1, b1, hr1⟩
      have hstep_tail := htr.2.1 j hj_lt
      rcases hstep_tail with ⟨w, hw1, hcmd⟩
      have hdec_j : decodeCStoreA A (cPairA A np (betaA A a b j)) =
          ⟨np, succA A w, decodeCMemA A (cSndA A (betaA A a b j))⟩ := by
        simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA]
        exact congrArg (fun t => CStoreA.mk np t _) hw1
      have hdec_sj : decodeCStoreA A (cPairA A np (betaA A a b (succA A j))) =
          ⟨np, cFstA A (betaA A a b (succA A j)),
            decodeCMemA A (cSndA A (betaA A a b (succA A j)))⟩ := by
        simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA]
      have henum : enumStep E (decodeCStoreA A (cPairA A np (betaA A a b j))) =
          some (decodeCStoreA A (cPairA A np (betaA A a b (succA A j)))) := by
        rw [hdec_j, hdec_sj]
        unfold enumStep
        dsimp only
        simp only [ite_eq_right ((basicLaws_of_model hPA).succ_ne_zero w), sub_succ_one hPA w, hcmd, Option.map_some]
      rcases enum_single hPA henum with ⟨a2, b2, hr2⟩
      rcases enum_trans hPA hr1 hr2 with ⟨a', b', hr'⟩
      refine ⟨a', b', ?_⟩
      simpa only [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero] using hr'
  rcases hall k (pa_le_refl hPA k) with ⟨a', b', hr⟩
  rw [pa_decodeCStoreA_encode hPA, htr.2.2] at hr
  simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA] at hr
  exact ⟨a', b', hr⟩


end Turing.Calculus.CGB2.BeforeAX.Internal
