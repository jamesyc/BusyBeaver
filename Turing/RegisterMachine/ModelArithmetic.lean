/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.Arithmetic.Model.PA.Coding
public import Turing.RegisterMachine.Basic

/-! Internal register states, steps, and traces in a first-order PA model. -/

@[expose] public section

namespace Turing.Arithmetic.Model

open FirstOrder FirstOrder.Language


section RMArith

/-- Register-machine state whose register contents live in an arbitrary `L_arith`-structure `A`. -/
structure ArithRMState (A : Type*) (R P : ℕ) where
  pc : Fin P
  regs : Fin R → A

/-- Pack a finite tuple `Fin n → A` into a single element of `A` using right-nested `cPairA`. -/
noncomputable def packFinA (A : Type*) [L_arith.Structure A] : {n : ℕ} → (Fin n → A) → A
  | 0, _ => zeroA A
  | _ + 1, f => cPairA A (f 0) (packFinA A (fun i => f i.succ))

/-- Unpack a finite tuple `Fin n → A` from a single element of `A` using `cFstA`/`cSndA`. -/
noncomputable def unpackFinA (A : Type*) [L_arith.Structure A] : (n : ℕ) → A → Fin n → A
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.cons (cFstA A z) (unpackFinA A n (cSndA A z))

theorem pa_unpackFin_packFin {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) :
    ∀ {n : ℕ} (f : Fin n → A), unpackFinA A n (packFinA A f) = f := by
  intro n f
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpackFinA, packFinA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [unpackFinA, packFinA, Fin.cons_succ, cSndA]
      rw [(Prod.ext_iff.mp (pa_cUnpair_cPair hPA (f 0) (packFinA A fun k => f k.succ))).2]
      exact congrFun (ih (fun k => f k.succ)) j

/-- Encode an `ArithRMState A R P` into a single element of `A` via `cPairA pc (packFinA regs)`. -/
noncomputable def encodeRMStateA (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (s : ArithRMState A R P) : A :=
  cPairA A (ofNatA A s.pc.val) (packFinA A s.regs)

theorem pa_encodeRMState_inj {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    {s₁ s₂ : ArithRMState A R P} (h : encodeRMStateA A s₁ = encodeRMStateA A s₂) : s₁ = s₂ := by
  have h1 := pa_cPair_inj hPA h
  have hpc : s₁.pc = s₂.pc := Fin.ext (pa_ofNat_inj hPA h1.1)
  have hregs : s₁.regs = s₂.regs := by
    have hu := congrArg (unpackFinA A R) h1.2
    simpa only [pa_unpackFin_packFin hPA] using hu
  cases s₁; cases s₂; cases hpc; subst hregs; rfl

/-- Single register-machine step relation in `A` (stuttering on `.halt`). -/
def ArithRMStep (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (s s' : ArithRMState A R P) : Prop :=
  match prog s.pc with
  | .halt => s' = s
  | .jmp tgt => s' = { pc := tgt, regs := s.regs }
  | .inc k nxt =>
    s' = { pc := nxt, regs := Turing.Store.set s.regs k (succA A (s.regs k)) }
  | .decNZ k zNxt nzNxt =>
    (s.regs k = zeroA A ∧ s' = { pc := zNxt, regs := s.regs }) ∨
    (∃ r' : A, s.regs k = succA A r' ∧
      s' = { pc := nzNxt, regs := Turing.Store.set s.regs k r' })

/-- Single register-machine step on `encodeRMStateA` codes inside `A`. -/
def ArithRMStepCode (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (z z' : A) : Prop :=
  ∃ s s' : ArithRMState A R P,
    z = encodeRMStateA A s ∧ z' = encodeRMStateA A s' ∧ ArithRMStep A prog s s'

/-- `k`-step `β`-sequence reachability for `prog` from `s₀` to `sₖ` inside `A`. -/
def ArithRMReaches (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (k a b : A) (s₀ sₖ : ArithRMState A R P) : Prop :=
  betaA A a b (zeroA A) = encodeRMStateA A s₀ ∧
  (∀ i : A, ltA A i k → ArithRMStepCode A prog (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = encodeRMStateA A sₖ

/-- `prog` reaches a `.halt` instruction from `s₀` along a `β`-coded trajectory of length `k` in
`A`. -/
def ArithRMHalts (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (s₀ : ArithRMState A R P) : Prop :=
  ∃ (k a b : A) (sₖ : ArithRMState A R P),
    ArithRMReaches A prog k a b s₀ sₖ ∧ prog sₖ.pc = .halt

theorem arithRMStep_single_step {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) {s₀ s₁ : ArithRMState A R P} (h : ArithRMStep A prog s₀ s₁) :
    ∃ a b : A, ArithRMReaches A prog (ofNatA A 1) a b s₀ s₁ := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (encodeRMStateA A s₀) with ⟨a₀, b₀, _, h0⟩
  rcases pa_beta_extend hPA a₀ b₀ (ofNatA A 1) (encodeRMStateA A s₁) with ⟨a, b, hagree, h1⟩
  refine ⟨a, b, ?_, ?_, h1⟩
  · have hlt : ltA A (zeroA A) (ofNatA A 1) :=
      ⟨zeroA A, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_zero_add hPA]⟩
    rw [hagree (zeroA A) hlt, h0]
  · intro i hi
    rcases pa_lt_ofNat_cases hPA hi with ⟨k, hk, rfl⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [pa_ofNat_zero, hagree (zeroA A) ⟨zeroA A, by rw [pa_ofNat_succ, pa_ofNat_zero,
      pa_zero_add hPA]⟩,
      h0, show succA A (zeroA A) = ofNatA A 1 from rfl, h1]
    exact ⟨s₀, s₁, rfl, rfl, h⟩

theorem arithRMReaches_trans {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) {k₁ a₁ b₁ k₂ a₂ b₂ : A} {s₀ s₁ s₂ : ArithRMState A R P}
    (h1 : ArithRMReaches A prog k₁ a₁ b₁ s₀ s₁)
    (h2 : ArithRMReaches A prog k₂ a₂ b₂ s₁ s₂) :
    ∃ a b : A, ArithRMReaches A prog (addA A k₁ k₂) a b s₀ s₂ := by
  have hP : Definable1 A (fun m => ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j)) := by
    have h_b1 : DefinableFun1 A (betaA A a₁ b₁) := pa_definableFun1_beta_left hPA a₁ b₁
    have h_b2 : DefinableFun1 A (betaA A a₂ b₂) := pa_definableFun1_beta_left hPA a₂ b₂
    have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
    -- Pack `(m, a, b)` as `u = cPair m (cPair a b)`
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

end RMArith

end Turing.Arithmetic.Model
