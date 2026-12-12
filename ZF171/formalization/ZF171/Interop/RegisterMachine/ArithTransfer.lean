/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.Interop.RegisterMachine.ArithDefinability

/-! Preservation of arithmetic register halting under program transformations and standard execution. -/

@[expose] public section

namespace ZF171.Interop.RegisterMachine

open _root_.FirstOrder _root_.FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1

section RMDefinability

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
def ArithRMHaltsCode (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (u : A) : Prop :=
  ∃ s : ArithRMState A R P, u = encodeRMStateA A s ∧ ArithRMHalts A prog s

theorem pa_definable1_arithRMHaltsCode {R P : ℕ} (prog : RMProg R P) :
    Definable1 A (ArithRMHaltsCode A prog) := by
  let haltPCs := (List.finRange P).filter fun pc =>
    match prog pc with | .halt => true | _ => false
  have hpc : ∀ pc : Fin P, pc ∈ haltPCs ↔ prog pc = .halt := by
    intro pc
    cases h : prog pc <;> simp [haltPCs, h]
  have hdef : Definable1 A (fun u => ∃ v : A,
      ArithRMReachesExistsCode A prog u v ∧
        ∃ pc ∈ haltPCs, cFstA A v = ofNatA A pc.val) :=
    Definable1.ex ((pa_definable2_arithRMReachesExists hPA prog).and
      (Definable2.of_right (definable1_exists_mem haltPCs (fun _ _ =>
        Definable1.eq_const_right (pa_definableFun1_cFst hPA)))))
  refine Definable1.equiv (fun u => ?_) hdef
  constructor
  · rintro ⟨s, hu, len, a, b, t, hreach, ht⟩
    exact ⟨encodeRMStateA A t, ⟨s, t, len, a, b, hu, rfl, hreach⟩,
      t.pc, (hpc t.pc).mpr ht, by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]⟩
  · rintro ⟨v, ⟨s, t, len, a, b, hu, hv, hreach⟩, pc, hmem, hf⟩
    rw [hv] at hf
    simp only [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA] at hf
    have heq : t.pc = pc := Fin.ext (pa_ofNat_inj hPA hf)
    exact ⟨s, hu, len, a, b, t, hreach, heq.symm ▸ (hpc pc).mp hmem⟩

end RMDefinability

section RMTransfer

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem arithRMHalts_refl {R P : ℕ} (prog : RMProg R P)
    (s : ArithRMState A R P) (hp : prog s.pc = .halt) :
    ArithRMHalts A prog s := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (encodeRMStateA A s) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, s, ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩, hp⟩

theorem arithRMHalts_of_step {R P : ℕ} (prog : RMProg R P)
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁) (hh : ArithRMHalts A prog s₁) :
    ArithRMHalts A prog s₀ := by
  rcases arithRMStep_single_step hPA prog hs with ⟨a₁, b₁, hr1⟩
  rcases hh with ⟨k₂, a₂, b₂, sₖ, hr2, hp⟩
  rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
  exact ⟨addA A (ofNatA A 1) k₂, a, b, sₖ, hr, hp⟩

omit hPA in
theorem arithRMHalts_congr_prog {R P : ℕ} (prog₁ prog₂ : RMProg R P)
    (heq : ∀ pc : Fin P, prog₁ pc = prog₂ pc) (s : ArithRMState A R P) :
    ArithRMHalts A prog₁ s ↔ ArithRMHalts A prog₂ s := by
  have hfun : prog₁ = prog₂ := funext heq
  subst hfun
  exact Iff.rfl

omit hPA in
/-- Transport halting along an equality of program-counter bounds. -/
theorem arithRMHalts_castProg {R P Q : ℕ} (heq : P = Q)
    (p₁ : RMProg R P) (p₂ : RMProg R Q)
    (hcongr : ∀ pc : Fin P, p₂ (pc.cast heq) =
      match p₁ pc with
      | .halt => .halt
      | .jmp t => .jmp (t.cast heq)
      | .inc r nxt => .inc r (nxt.cast heq)
      | .decNZ r z nz => .decNZ r (z.cast heq) (nz.cast heq))
    (s₀ : ArithRMState A R P) (h : ArithRMHalts A p₁ s₀) :
    ArithRMHalts A p₂ ⟨s₀.pc.cast heq, s₀.regs⟩ := by
  subst heq
  have hpeq : p₂ = p₁ := by
    funext pc
    have h1 := hcongr pc
    cases hp : p₁ pc <;> simpa [hp] using h1
  rw [hpeq]
  exact h

theorem arithRMHalts_perm_iff {R P : ℕ} (p inv : Fin R → Fin R)
    (hinv1 : (List.finRange R).all (fun r => inv (p r) == r) = true)
    (hinv2 : (List.finRange R).all (fun r => p (inv r) == r) = true)
    (prog : RMProg R P) (s : ArithRMState A R P) :
    ArithRMHalts A (fun pc => mapRMInstr p (prog pc)) ⟨s.pc, fun r => s.regs (inv r)⟩ ↔
      ArithRMHalts A prog s := by
  have hp1 : ∀ r, inv (p r) = r := by
    intro r; rw [List.all_eq_true] at hinv1; simpa using hinv1 r (List.mem_finRange r)
  have hp2 : ∀ r, p (inv r) = r := by
    intro r; rw [List.all_eq_true] at hinv2; simpa using hinv2 r (List.mem_finRange r)
  let permS : (Fin R → Fin R) → ArithRMState A R P → ArithRMState A R P :=
    fun fn st => ⟨st.pc, fun r => st.regs (fn r)⟩
  have hstep_fwd : ∀ (fn1 fn2 : Fin R → Fin R) (pr1 pr2 : RMProg R P),
      (∀ r, fn1 (fn2 r) = r) → (∀ r, fn2 (fn1 r) = r) →
      (∀ pc, pr1 pc = mapRMInstr fn2 (pr2 pc)) →
      ∀ s₁ s₂, ArithRMStep A pr2 s₁ s₂ → ArithRMStep A pr1 (permS fn1 s₁) (permS fn1 s₂) := by
    intro fn1 fn2 pr1 pr2 h12 h21 hpr s₁ s₂ hs
    unfold ArithRMStep at hs ⊢
    rw [hpr s₁.pc]
    cases hpi : pr2 s₁.pc with
    | halt =>
      simp only [hpi, mapRMInstr] at hs ⊢; subst hs; rfl
    | jmp tgt =>
      simp only [hpi, mapRMInstr] at hs ⊢; subst hs; rfl
    | inc k nxt =>
      simp only [hpi, mapRMInstr] at hs ⊢; subst hs
      dsimp only [permS]; congr 1; funext r
      by_cases hr : r = fn2 k
      · subst hr; simp [h12]
      · have hne : fn1 r ≠ k := fun h => hr ((h21 r).symm.trans (congrArg fn2 h))
        simp [hr, hne]
    | decNZ k zNxt nzNxt =>
      simp only [hpi, mapRMInstr] at hs ⊢
      rcases hs with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
      · left; dsimp only [permS]; exact ⟨by simpa [h12] using hz, rfl⟩
      · right; dsimp only [permS]; refine ⟨r', by simpa [h12] using hsucc, ?_⟩
        congr 1; funext r
        by_cases hr : r = fn2 k
        · subst hr; simp [h12]
        · have hne : fn1 r ≠ k := fun h => hr ((h21 r).symm.trans (congrArg fn2 h))
          simp [hr, hne]
  have hdir : ∀ (fn1 fn2 : Fin R → Fin R) (pr1 pr2 : RMProg R P),
      (∀ r, fn1 (fn2 r) = r) → (∀ r, fn2 (fn1 r) = r) →
      (∀ pc, pr1 pc = mapRMInstr fn2 (pr2 pc)) →
      ∀ st, ArithRMHalts A pr2 st → ArithRMHalts A pr1 (permS fn1 st) := by
    intro fn1 fn2 pr1 pr2 h12 h21 hpr st ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
    let PermRel : A → A → Prop := fun u u' =>
      iterSndA A R (cSndA A u) = zeroA A ∧
      iterSndA A R (cSndA A u') = zeroA A ∧
      cFstA A u' = cFstA A u ∧
      ∀ r ∈ List.finRange R, unpackFinA A R (cSndA A u') r = unpackFinA A R (cSndA A u) (fn1 r)
    have hPermRel_def : Definable2 A PermRel := by
      have h1 : Definable2 A (fun u _ => iterSndA A R (cSndA A u) = zeroA A) :=
        Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
          (pa_definableFun1_cSnd hPA)))
      have h2 : Definable2 A (fun _ u' => iterSndA A R (cSndA A u') = zeroA A) :=
        Definable2.of_right (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
          (pa_definableFun1_cSnd hPA)))
      have h3 : Definable2 A (fun u u' => cFstA A u' = cFstA A u) :=
        Definable2.eq_fun2 (DefinableFun2.comp_right (pa_definableFun1_cFst hPA))
          (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
      have h4 : Definable2 A (fun u u' =>
          ∀ r ∈ List.finRange R,
            unpackFinA A R (cSndA A u') r = unpackFinA A R (cSndA A u) (fn1 r)) :=
        definable2_forall_mem (List.finRange R) (fun r _ =>
          Definable2.eq_fun2
            (DefinableFun2.comp_right ((pa_definableFun1_unpackFinA hPA r).comp
              (pa_definableFun1_cSnd hPA)))
            (DefinableFun2.comp_left ((pa_definableFun1_unpackFinA hPA (fn1 r)).comp
              (pa_definableFun1_cSnd hPA))))
      exact h1.and (h2.and (h3.and h4))
    have hPermRel_spec : ∀ st₁ : ArithRMState A R P,
        PermRel (encodeRMStateA A st₁) (encodeRMStateA A (permS fn1 st₁)) := fun st₁ => by
      have hs1 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A st₁)).mp ⟨st₁, rfl⟩
      have hs2 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A (permS fn1 st₁))).mp
        ⟨permS fn1 st₁, rfl⟩
      refine ⟨hs1.2, hs2.2, by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA, permS],
        fun r _ => ?_⟩
      simp [encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA, permS]
    have hPermRel_uniq : ∀ (st₁ : ArithRMState A R P) (u' : A),
        PermRel (encodeRMStateA A st₁) u' → u' = encodeRMStateA A (permS fn1 st₁) := by
      rintro st₁ u' ⟨_, hs2, hpc, hregs⟩
      have hpack : cSndA A u' = packFinA A (unpackFinA A R (cSndA A u')) :=
        (pa_packFinA_unpackFinA_iff hPA _).mpr hs2
      have hrf : unpackFinA A R (cSndA A u') = (permS fn1 st₁).regs := by
        funext r
        have hr := hregs r (List.mem_finRange r)
        simpa [encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA,
          permS] using hr
      have hpc' : cFstA A u' = ofNatA A (permS fn1 st₁).pc.val := by
        simpa [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA, permS] using hpc
      calc u' = cPairA A (cFstA A u') (cSndA A u') := (pa_cPair_cUnpair hPA u').symm
        _ = cPairA A (ofNatA A (permS fn1 st₁).pc.val) (packFinA A (permS fn1 st₁).regs) := by
          rw [hpc', hpack, hrf]
    let P_perm : A → Prop := fun d =>
      ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cFstA A (cSndA A w) →
        PermRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w)) →
        ArithRMHaltsCode A pr1 (cSndA A (cSndA A w))
    have hP_def : Definable1 A P_perm := by
      refine Definable1.all ?_
      have fi : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
      have fu : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
        (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have fu' : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
        (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_eq : (fun w => betaA A a b (cFstA A w)) =
          fun w => modA A a (addA A (ofNatA A 1) (mulA A (succA A (cFstA A w)) b)) := by
        funext w; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) := by
        rw [hbeta_eq]
        exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
          (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
            (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp fi)
              (DefinableFun1.const b)))
      have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
        Definable2.eq_fun2
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
          (DefinableFun2.const k)
      have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cFstA A (cSndA A w)) :=
        Definable2.of_right (Definable1.eq_funs hbeta1 fu)
      have h3 : Definable2 A (fun _ w => PermRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w))) :=
        Definable2.of_right (Definable1.comp2 hPermRel_def fu fu')
      have h4 : Definable2 A (fun _ w => ArithRMHaltsCode A pr1 (cSndA A (cSndA A w))) :=
        Definable2.of_right (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA pr1) fu')
      exact h1.imp (h2.imp (h3.imp h4))
    have hall : ∀ d : A, P_perm d := by
      refine pa_induction hPA hP_def ?_ ?_
      · intro w hi hbw hpr_rel
        have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hi
        rw [hik, hk] at hbw
        have hu' : cSndA A (cSndA A w) = encodeRMStateA A (permS fn1 sₖ) :=
          hPermRel_uniq sₖ _ (hbw ▸ hpr_rel)
        rw [hu']
        refine ⟨permS fn1 sₖ, rfl, arithRMHalts_refl hPA pr1 _ ?_⟩
        rw [hpr sₖ.pc, hhalt]; rfl
      · intro d ih w hid hbw hpr_rel
        have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [pa_add_succ hPA] using hid⟩
        rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
        have hs1_eq : cFstA A (cSndA A w) = encodeRMStateA A s₁ := hbw.symm.trans h1
        have hu' : cSndA A (cSndA A w) = encodeRMStateA A (permS fn1 s₁) :=
          hPermRel_uniq s₁ _ (hs1_eq ▸ hpr_rel)
        let w' := cPairA A (succA A (cFstA A w))
          (cPairA A (encodeRMStateA A s₂) (encodeRMStateA A (permS fn1 s₂)))
        have hw'1 : cFstA A w' = succA A (cFstA A w) := by simp [w', cFstA, pa_cUnpair_cPair hPA]
        have hw'2 : cFstA A (cSndA A w') = encodeRMStateA A s₂ := by
          simp [w', cFstA, cSndA, pa_cUnpair_cPair hPA]
        have hw'3 : cSndA A (cSndA A w') = encodeRMStateA A (permS fn1 s₂) := by
          simp [w', cSndA, pa_cUnpair_cPair hPA]
        have hid' : addA A (cFstA A w') d = k := by
          rw [hw'1, pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
        have hh2 : ArithRMHaltsCode A pr1 (encodeRMStateA A (permS fn1 s₂)) := by
          simpa [hw'3] using ih w' hid' (by rw [hw'1, h2, hw'2])
            (by rw [hw'2, hw'3]; exact hPermRel_spec s₂)
        rcases hh2 with ⟨s₂', hs2'eq, hh2'⟩
        have hs2_inj := pa_encodeRMState_inj hPA hs2'eq
        subst hs2_inj
        rw [hu']
        exact ⟨permS fn1 s₁, rfl, arithRMHalts_of_step hPA pr1
          (hstep_fwd fn1 fn2 pr1 pr2 h12 h21 hpr s₁ s₂ hst12) hh2'⟩
    let w0 := cPairA A (zeroA A) (cPairA A (encodeRMStateA A st) (encodeRMStateA A (permS fn1 st)))
    have hh0 : ArithRMHaltsCode A pr1 (encodeRMStateA A (permS fn1 st)) := by
      simpa [w0, cFstA, cSndA, pa_cUnpair_cPair hPA] using
        hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
          (by simp [w0, cFstA, cSndA, pa_cUnpair_cPair hPA, h0])
          (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact hPermRel_spec st)
    rcases hh0 with ⟨s0', hs0eq, hh0'⟩
    rw [pa_encodeRMState_inj hPA hs0eq]
    exact hh0'
  constructor
  · intro hh
    have hmap : ∀ pc : Fin P, prog pc = mapRMInstr inv ((fun pc => mapRMInstr p (prog pc)) pc) := by
      intro pc
      dsimp only
      cases prog pc <;> simp [mapRMInstr, hp1]
    have hback := hdir p inv prog (fun pc => mapRMInstr p (prog pc)) hp2 hp1 hmap
      ⟨s.pc, fun r => s.regs (inv r)⟩ hh
    have hst_eq : permS p ⟨s.pc, fun r => s.regs (inv r)⟩ = s := by
      simp only [permS, hp1]
    rwa [hst_eq] at hback
  · exact hdir inv p (fun pc => mapRMInstr p (prog pc)) prog hp1 hp2 (fun _ => rfl) s

theorem arithRMHalts_bypass_fwd {R P : ℕ} (prog prog' : RMProg R P)
    (hb : ∀ pc : Fin P, isBypassStep prog prog' pc = true) (s₀ : ArithRMState A R P)
    (hh : ArithRMHalts A prog s₀) :
    ArithRMHalts A prog' s₀ := by
  have hb' : ∀ pc : Fin P, prog' pc = prog pc ∨
      ∃ i : Fin P, prog pc = .jmp i ∧ prog' pc = prog i ∧ (∀ tgt, prog i ≠ .jmp tgt) := by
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
        | jmp tgt => simp [hi] at hJmp
        | inc _ _ =>
          simp only [hi, beq_iff_eq] at hJmp; exact ⟨i, rfl, hJmp.trans hi.symm,
            fun _ h => by rw [hi] at h; cases h⟩
        | decNZ _ _ _ =>
          simp only [hi, beq_iff_eq] at hJmp; exact ⟨i, rfl, hJmp.trans hi.symm,
            fun _ h => by rw [hi] at h; cases h⟩
        | halt =>
          simp only [hi, beq_iff_eq] at hJmp; exact ⟨i, rfl, hJmp.trans hi.symm,
            fun _ h => by rw [hi] at h; cases h⟩
      | inc _ _ => simp [hp] at hJmp
      | decNZ _ _ _ => simp [hp] at hJmp
      | halt => simp [hp] at hJmp
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let P_bp : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cSndA A w →
      ArithRMHaltsCode A prog' (cSndA A w)
  have hP_def : Definable1 A P_bp := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta_eq : (fun w => betaA A a b (cFstA A w)) =
        fun w => modA A a (addA A (ofNatA A 1) (mulA A (succA A (cFstA A w)) b)) := by
      funext w; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) := by
      rw [hbeta_eq]
      exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
        (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
          (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp fi)
            (DefinableFun1.const b)))
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cSndA A w) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCode A prog' (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA prog') fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_bp d := by
    refine pa_strong_induction hPA hP_def ?_
    intro d ih w hid hbw
    rcases pa_cases hPA d with rfl | ⟨d', rfl⟩
    · have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hid
      rw [hik, hk] at hbw
      rw [← hbw]
      refine ⟨sₖ, rfl, arithRMHalts_refl hPA prog' sₖ ?_⟩
      rcases hb' sₖ.pc with hEq | ⟨_, hpi, _, _⟩
      · exact hEq.trans hhalt
      · rw [hpi] at hhalt; cases hhalt
    · have hilt : ltA A (cFstA A w) k := ⟨d', by simpa [pa_add_succ hPA] using hid⟩
      rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
      have hu_eq : cSndA A w = encodeRMStateA A s₁ := hbw.symm.trans h1
      rw [hu_eq]
      rcases hb' s₁.pc with hEq | ⟨j, hjmp, hbp, hnj⟩
      · cases hpi : prog s₁.pc with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_refl hPA prog' s₁ (hEq.trans hpi)⟩
        | _ =>
          have hst' : ArithRMStep A prog' s₁ s₂ := by
            unfold ArithRMStep at hst12 ⊢
            rwa [hEq]
          let w' := cPairA A (succA A (cFstA A w)) (encodeRMStateA A s₂)
          have hd'_lt : ltA A d' (succA A d') := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
          have hid' : addA A (cFstA A w') d' = k := by
            simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← pa_add_succ hPA]
            exact hid
          have hbw' : betaA A a b (cFstA A w') = cSndA A w' := by
            simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
          rcases ih d' hd'_lt w' hid' hbw' with ⟨s₂', hs2eq, hh2⟩
          simp only [w', cSndA, pa_cUnpair_cPair hPA] at hs2eq
          rw [← pa_encodeRMState_inj hPA hs2eq] at hh2
          exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog' hst' hh2⟩
      · have hs2_eq : s₂ = ⟨j, s₁.regs⟩ := by
          unfold ArithRMStep at hst12
          rw [hjmp] at hst12
          exact hst12
        cases hpj : prog j with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_refl hPA prog' s₁ (hbp.trans hpj)⟩
        | jmp tgt => exact absurd hpj (hnj tgt)
        | _ =>
          have hd'_ne : d' ≠ zeroA A := by
            intro hd0
            rw [hd0] at hid
            have hsk_i : succA A (cFstA A w) = k := by
              simpa [pa_add_succ hPA, pa_add_zero hPA] using hid
            rw [hsk_i, hk] at h2
            have hs2_k := pa_encodeRMState_inj hPA h2
            rw [hs2_k, hs2_eq] at hhalt
            rw [hhalt] at hpj; cases hpj
          rcases pa_cases hPA d' with rfl | ⟨d'', rfl⟩
          · exact absurd rfl hd'_ne
          · have hi1_lt : ltA A (succA A (cFstA A w)) k := by
              refine ⟨d'', ?_⟩
              simpa [pa_succ_add hPA, pa_add_succ hPA] using hid
            rcases hsteps (succA A (cFstA A w)) hi1_lt with ⟨s₂', s₃, h2', h3', hst23⟩
            have hs2'_eq : s₂' = s₂ := pa_encodeRMState_inj hPA (h2'.symm.trans h2)
            subst hs2'_eq
            have hst13 : ArithRMStep A prog' s₁ s₃ := by
              unfold ArithRMStep at hst23 ⊢
              rw [hbp]
              rw [hs2_eq] at hst23
              dsimp only at hst23
              rw [hpj] at hst23 ⊢
              exact hst23
            let w'' := cPairA A (succA A (succA A (cFstA A w))) (encodeRMStateA A s₃)
            have hd''_lt : ltA A d'' (succA A (succA A d'')) :=
              ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_succ hPA,
                pa_add_zero hPA]⟩
            have hid'' : addA A (cFstA A w'') d'' = k := by
              simp only [w'', cFstA, pa_cUnpair_cPair hPA]
              rw [pa_succ_add hPA, pa_succ_add hPA, ← pa_add_succ hPA, ← pa_add_succ hPA]
              exact hid
            have hbw'' : betaA A a b (cFstA A w'') = cSndA A w'' := by
              simp only [w'', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h3'
            rcases ih d'' hd''_lt w'' hid'' hbw'' with ⟨s₃', hs3eq, hh3⟩
            simp only [w'', cSndA, pa_cUnpair_cPair hPA] at hs3eq
            rw [← pa_encodeRMState_inj hPA hs3eq] at hh3
            exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog' hst13 hh3⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  rcases hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h0) with ⟨s0', hs0eq, hh0⟩
  simp only [w0, cSndA, pa_cUnpair_cPair hPA] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

omit hPA in
theorem rmStep_arithRMStep {R P : ℕ} (prog : RMProg R P) {s₁ s₂ : RMState R P}
    (h : rmStep prog s₁ = some s₂) :
    ArithRMStep A prog (ArithRMState.ofNat A s₁) (ArithRMState.ofNat A s₂) := by
  unfold rmStep at h
  unfold ArithRMStep ArithRMState.ofNat
  dsimp only
  cases hpi : prog s₁.pc with
  | halt => simp [hpi] at h
  | jmp tgt => simp only [hpi, Option.some.injEq] at h; subst h; rfl
  | inc k nxt =>
    simp only [hpi, Option.some.injEq] at h; subst h
    congr 1; funext r
    by_cases hr : r = k
    · subst hr; simp [updateReg, pa_ofNat_succ]
    · simp [updateReg, hr]
  | decNZ k zNxt nzNxt =>
    simp only [hpi] at h
    cases hk : s₁.regs k with
    | zero =>
      simp only [hk, Option.some.injEq] at h; subst h
      left; exact ⟨by rw [hk]; rfl, rfl⟩
    | succ r' =>
      simp only [hk, Option.some.injEq] at h; subst h
      right; refine ⟨ofNatA A r', by simp [hk, pa_ofNat_succ], ?_⟩
      congr 1; funext r
      by_cases hr : r = k
      · subst hr; simp [updateReg]
      · simp [updateReg, hr]

private theorem rmSteps_arithRMReaches {R P : ℕ} (prog : RMProg R P) :
    ∀ {k : ℕ} {s₁ s₂ : RMState R P},
      rmSteps prog k s₁ = some s₂ →
      ∃ a b : A, ArithRMReaches A prog (ofNatA A k) a b
        (ArithRMState.ofNat A s₁) (ArithRMState.ofNat A s₂)
  | 0, s₁, s₂, h => by
    simp only [rmSteps, Option.some.injEq] at h; subst h
    rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
        (encodeRMStateA A (ArithRMState.ofNat A s₁)) with ⟨a, b, _, h0⟩
    exact ⟨a, b, h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
  | k + 1, s₁, s₂, h => by
    unfold rmSteps at h
    cases hs : rmStep prog s₁ with
    | none => simp [hs] at h
    | some sm =>
      simp only [hs] at h
      rcases arithRMStep_single_step hPA prog (rmStep_arithRMStep prog hs) with ⟨a₁, b₁, hr1⟩
      rcases rmSteps_arithRMReaches prog h with ⟨a₂, b₂, hr2⟩
      rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
      exact ⟨a, b, by simpa [Nat.add_comm 1 k, pa_ofNat_add hPA] using hr⟩

theorem arithRMHalts_of_rmStepsEq {R P : ℕ} {prog : RMProg R P} {k : ℕ} {s₁ s₂ : RMState R P}
    (h : ((rmSteps prog k s₁).map (rmStateEq · s₂)).getD false = true)
    (hh : ArithRMHalts A prog (ArithRMState.ofNat A s₂)) :
    ArithRMHalts A prog (ArithRMState.ofNat A s₁) := by
  cases hrs : rmSteps prog k s₁ with
  | none => simp [hrs] at h
  | some sm =>
    simp only [hrs, Option.map_some, Option.getD_some] at h
    rw [eq_of_rmStateEq h] at hrs
    rcases rmSteps_arithRMReaches hPA prog hrs with ⟨a₁, b₁, hr1⟩
    rcases hh with ⟨k₂, a₂, b₂, sₖ, hr2, hp⟩
    rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
    exact ⟨addA A (ofNatA A k) k₂, a, b, sₖ, hr, hp⟩

end RMTransfer

end ZF171.Interop.RegisterMachine
