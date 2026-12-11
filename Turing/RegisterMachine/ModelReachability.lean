/- Adapted from cited upstream arithmetic simulation proofs. See Turing/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see Turing/NOTICE.md.
-/
module
public import Turing.RegisterMachine.Program
public import Turing.Arithmetic.Definability.FiniteLists
public import Turing.RegisterMachine.ModelArithmetic

/-! Definability and register renaming for model-coded register-machine runs. -/

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Turing.RegisterMachine.ModelReachability
open FirstOrder FirstOrder.Language
open Turing.ModelMachine.Sigma1
open Turing.ModelMachine.VMCorrectness (RMInstr RMProg)

export Turing.ModelMachine.Sigma1 (definable1_exists_mem definable2_exists_mem definable2_forall_mem)

section RMReachesDefinability

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def iterSndA (A : Type) [L_arith.Structure A] : ℕ → A → A
  | 0, z => z
  | n + 1, z => iterSndA A n (cSndA A z)

theorem pa_definableFun1_iterSndA (n : ℕ) : DefinableFun1 A (iterSndA A n) := by
  induction n with
  | zero => exact DefinableFun1.id
  | succ n ih => exact ih.comp (pa_definableFun1_cSnd hPA)

theorem pa_definableFun1_unpackFinA {n : ℕ} (i : Fin n) :
    DefinableFun1 A (fun z => unpackFinA A n z i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [unpackFinA] using pa_definableFun1_cFst hPA
    · simpa [unpackFinA] using (ih j).comp (pa_definableFun1_cSnd hPA)

theorem pa_packFinA_unpackFinA_iff :
    ∀ {n : ℕ} (z : A), z = packFinA A (unpackFinA A n z) ↔ iterSndA A n z = zeroA A
  | 0, z => by simp [packFinA, iterSndA]
  | n + 1, z => by
    simp only [packFinA, unpackFinA, Fin.cons_zero, Fin.cons_succ, iterSndA]
    constructor
    · intro h
      have hpair := congrArg (cSndA A) h
      have h2 : cSndA A z = packFinA A (unpackFinA A n (cSndA A z)) := by
        calc cSndA A z
            = cSndA A (cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z)))) := hpair
          _ = packFinA A (unpackFinA A n (cSndA A z)) :=
              (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
      exact (pa_packFinA_unpackFinA_iff (cSndA A z)).mp h2
    · intro h
      have hsnd := (pa_packFinA_unpackFinA_iff (cSndA A z)).mpr h
      calc z = cPairA A (cFstA A z) (cSndA A z) := (pa_cPair_cUnpair hPA z).symm
        _ = cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z))) := by rw [← hsnd]

theorem pa_iterSndA_packFinA :
    ∀ {n : ℕ} (f : Fin n → A), iterSndA A n (packFinA A f) = zeroA A :=
  fun f => (pa_packFinA_unpackFinA_iff hPA _).mp (by rw [pa_unpackFin_packFin hPA])

theorem pa_exists_encodeRMState_iff {R P : ℕ} (u : A) :
    (∃ s : ArithRMState A R P, u = encodeRMStateA A s) ↔
      (∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) ∧
      iterSndA A R (cSndA A u) = zeroA A := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨s.pc, List.mem_finRange _, ?_⟩, ?_⟩
    · simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [encodeRMStateA, cSndA, (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2]
      exact pa_iterSndA_packFinA hPA s.regs
  · rintro ⟨⟨pc, _, hpc⟩, hsnd⟩
    refine ⟨⟨pc, unpackFinA A R (cSndA A u)⟩, ?_⟩
    have hpack : cSndA A u = packFinA A (unpackFinA A R (cSndA A u)) :=
      (pa_packFinA_unpackFinA_iff hPA (cSndA A u)).mpr hsnd
    unfold encodeRMStateA
    rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]

theorem pa_definable1_exists_encodeRMState {R P : ℕ} :
    Definable1 A (fun u => ∃ s : ArithRMState A R P, u = encodeRMStateA A s) := by
  refine Definable1.equiv (fun u => pa_exists_encodeRMState_iff hPA u) ?_
  have hpc : Definable1 A (fun u => ∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) :=
    definable1_exists_mem (List.finRange P) (fun pc _ =>
      Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  have hsnd : Definable1 A (fun u => iterSndA A R (cSndA A u) = zeroA A) :=
    Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA))
  exact hpc.and hsnd

theorem pa_definable2_arithRMStepCode {R P : ℕ} (prog : RMProg R P) :
    Definable2 A (ArithRMStepCode A prog) := by
  let r1 : Fin R → A → A := fun i u => unpackFinA A R (cSndA A u) i
  have hr1 : ∀ i : Fin R, DefinableFun1 A (r1 i) := fun i =>
    (pa_definableFun1_unpackFinA hPA i).comp (pa_definableFun1_cSnd hPA)
  have heq : ∀ u₁ u₂ : A, ArithRMStepCode A prog u₁ u₂ ↔
      iterSndA A R (cSndA A u₁) = zeroA A ∧
      iterSndA A R (cSndA A u₂) = zeroA A ∧
      (∃ pc ∈ List.finRange P,
        cFstA A u₁ = ofNatA A pc.val ∧
        match prog pc with
        | .halt => u₂ = u₁
        | .jmp tgt =>
          cFstA A u₂ = ofNatA A tgt.val ∧ ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁
        | .inc k nxt =>
          cFstA A u₂ = ofNatA A nxt.val ∧
          r1 k u₂ = succA A (r1 k u₁) ∧
          ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁
        | .decNZ k zNxt nzNxt =>
          (r1 k u₁ = zeroA A ∧ cFstA A u₂ = ofNatA A zNxt.val ∧
            ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) ∨
          (r1 k u₁ = succA A (r1 k u₂) ∧ cFstA A u₂ = ofNatA A nzNxt.val ∧
            ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁)) := by
    intro u₁ u₂
    constructor
    · rintro ⟨s₁, s₂, rfl, rfl, hstep⟩
      have h1 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₁)).mp ⟨s₁, rfl⟩
      have h2 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₂)).mp ⟨s₂, rfl⟩
      have hr1_s1 : ∀ i, r1 i (encodeRMStateA A s₁) = s₁.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hr1_s2 : ∀ i, r1 i (encodeRMStateA A s₂) = s₂.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hpc1 : cFstA A (encodeRMStateA A s₁) = ofNatA A s₁.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      have hpc2 : cFstA A (encodeRMStateA A s₂) = ofNatA A s₂.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      refine ⟨h1.2, h2.2, s₁.pc, List.mem_finRange _, hpc1, ?_⟩
      unfold ArithRMStep at hstep
      cases hpi : prog s₁.pc with
      | halt => simp only [hpi] at hstep; subst hstep; rfl
      | jmp tgt =>
        simp only [hpi] at hstep; subst hstep
        exact ⟨hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
      | inc k nxt =>
        simp only [hpi] at hstep; subst hstep
        refine ⟨hpc2, ?_, fun i _ hne => ?_⟩
        · rw [hr1_s1, hr1_s2]; simp
        · rw [hr1_s1, hr1_s2]; simp [hne]
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hstep
        rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
        · left; refine ⟨by rw [hr1_s1, hz], hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
        · right
          refine ⟨by rw [hr1_s1, hr1_s2, hsucc]; simp, hpc2, fun i _ hne => ?_⟩
          rw [hr1_s1, hr1_s2]; simp [hne]
    · rintro ⟨hs1, hs2, pc, _, hpc1, hbr⟩
      have hpack1 : cSndA A u₁ = packFinA A (r1 · u₁) := (pa_packFinA_unpackFinA_iff hPA _).mpr hs1
      have hpack2 : cSndA A u₂ = packFinA A (r1 · u₂) := (pa_packFinA_unpackFinA_iff hPA _).mpr hs2
      let s₁ : ArithRMState A R P := ⟨pc, fun i => r1 i u₁⟩
      have hu1 : u₁ = encodeRMStateA A s₁ := by
        unfold encodeRMStateA; rw [← hpc1, ← hpack1, pa_cPair_cUnpair hPA]
      cases hpi : prog pc with
      | halt =>
        simp only [hpi] at hbr
        subst hbr
        exact ⟨s₁, s₁, hu1, hu1, by dsimp only [ArithRMStep, s₁]; rw [hpi]⟩
      | jmp tgt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hregs⟩
        let s₂ : ArithRMState A R P := ⟨tgt, fun i => r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = (fun i => r1 i u₁) :=
            funext fun i => hregs i (List.mem_finRange i)
          dsimp only [encodeRMStateA, s₂]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | inc k nxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hk, hother⟩
        let s₂ : ArithRMState A R P := ⟨nxt, fun i => if i = k then succA A (r1 k u₁) else r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = s₂.regs := by
            funext i
            by_cases hi : i = k
            · subst hi; simp [s₂, hk]
            · simp [s₂, hi, hother i (List.mem_finRange i) hi]
          dsimp only [encodeRMStateA]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hz, hpc2, hregs⟩ | ⟨hsucc, hpc2, hother⟩
        · let s₂ : ArithRMState A R P := ⟨zNxt, fun i => r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => hregs i (List.mem_finRange i)
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inl ⟨hz, rfl⟩
        · let s₂ : ArithRMState A R P := ⟨nzNxt, fun i => if i = k then r1 k u₂ else r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := by
              funext i
              by_cases hi : i = k
              · subst hi; simp [s₂]
              · simp [s₂, hi, hother i (List.mem_finRange i) hi]
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inr ⟨r1 k u₂, hsucc, rfl⟩
  refine Definable2.equiv (fun u₁ u₂ => heq u₁ u₂) ?_
  have hs1 : Definable2 A (fun u₁ _ => iterSndA A R (cSndA A u₁) = zeroA A) :=
    Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  have hs2 : Definable2 A (fun _ u₂ => iterSndA A R (cSndA A u₂) = zeroA A) :=
    Definable2.of_right (Definable1.eq_const_right ((pa_definableFun1_iterSndA hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  refine hs1.and (hs2.and ?_)
  refine definable2_exists_mem (List.finRange P) (fun pc _ => ?_)
  have hpc1 : Definable2 A (fun u₁ _ => cFstA A u₁ = ofNatA A pc.val) :=
    Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  refine hpc1.and ?_
  have heqRegs : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) :=
    definable2_forall_mem (List.finRange R) (fun i _ =>
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i)))
  cases hpi : prog pc with
  | halt => exact Definable2.eq_fun2 DefinableFun2.snd DefinableFun2.fst
  | jmp tgt =>
    have hpc2 : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A tgt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    exact hpc2.and heqRegs
  | inc k nxt =>
    have hpc2 : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A nxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hk : Definable2 A (fun u₁ u₂ => r1 k u₂ = succA A (r1 k u₁)) :=
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 k))
        (DefinableFun2.comp_left (DefinableFun1.succ.comp (hr1 k)))
    have hother : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) :=
      definable2_forall_mem (List.finRange R) (fun i _ =>
        (Definable2.const (i ≠ k)).imp
          (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
    exact hpc2.and (hk.and hother)
  | decNZ k zNxt nzNxt =>
    have hz : Definable2 A (fun u₁ _ => r1 k u₁ = zeroA A) :=
      Definable2.of_left (Definable1.eq_const_right (hr1 k))
    have hpcZ : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A zNxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hsucc : Definable2 A (fun u₁ u₂ => r1 k u₁ = succA A (r1 k u₂)) :=
      Definable2.eq_fun2 (DefinableFun2.comp_left (hr1 k))
        (DefinableFun2.comp_right (DefinableFun1.succ.comp (hr1 k)))
    have hpcNZ : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A nzNxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hother : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) :=
      definable2_forall_mem (List.finRange R) (fun i _ =>
        (Definable2.const (i ≠ k)).imp
          (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
    exact (hz.and (hpcZ.and heqRegs)).or (hsucc.and (hpcNZ.and hother))

theorem pa_definableFun1_cPairA_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

omit hPA in
def ArithRMReachesExistsCode (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (u₁ u₂ : A) : Prop :=
  ∃ (s₁ s₂ : ArithRMState A R P) (len a b : A),
    u₁ = encodeRMStateA A s₁ ∧ u₂ = encodeRMStateA A s₂ ∧ ArithRMReaches A prog len a b s₁ s₂

theorem pa_definable2_arithRMReachesExists {R P : ℕ} (prog : RMProg R P) :
    Definable2 A (ArithRMReachesExistsCode A prog) := by
  let fk : A → A := fun w => cFstA A (cSndA A w)
  let fa : A → A := fun w => cFstA A (cSndA A (cSndA A w))
  let fb : A → A := fun w => cSndA A (cSndA A (cSndA A w))
  let fu1 : A → A := fun w => cFstA A (cFstA A w)
  let fu2 : A → A := fun w => cSndA A (cFstA A w)
  have hfk : DefinableFun1 A fk := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfa : DefinableFun1 A fa :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hfb : DefinableFun1 A fb :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hfu1 : DefinableFun1 A fu1 := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cFst hPA)
  have hfu2 : DefinableFun1 A fu2 := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cFst hPA)
  let betaF : A → A → A := fun w i => betaA A (fa w) (fb w) i
  have hbeta_eq : betaF = fun w i =>
    modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A i) (fb w))) := by
    funext w i
    simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  have hbetaF : DefinableFun2 A betaF := by
    rw [hbeta_eq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.comp_right DefinableFun1.succ)
          (DefinableFun2.comp_left hfb)))
  have hbetaS : DefinableFun2 A (fun w i => betaF w (succA A i)) := by
    have heq : (fun w i => betaF w (succA A i)) =
        fun w i => modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A (succA A i)) (fb w))) := by
      funext w i
      simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.comp_right (DefinableFun1.succ.comp DefinableFun1.succ))
          (DefinableFun2.comp_left hfb)))
  let StepBody : A → A → Prop := fun w i =>
    ltA A i (fk w) → ArithRMStepCode A prog (betaF w i) (betaF w (succA A i))
  have hStepBody : Definable2 A StepBody :=
    (Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)).imp
      (Definable2.app2 (pa_definable2_arithRMStepCode hPA prog) hbetaF hbetaS)
  have hAllSteps : Definable1 A (fun w => ∀ i : A, StepBody w i) :=
    Definable1.all hStepBody
  have hB0 : Definable1 A (fun w => betaF w (zeroA A) = fu1 w) :=
    Definable1.eq_funs (DefinableFun1.app2 hbetaF DefinableFun1.id (DefinableFun1.const (zeroA A)))
      hfu1
  have hBk : Definable1 A (fun w => betaF w (fk w) = fu2 w) :=
    Definable1.eq_funs (DefinableFun1.app2 hbetaF DefinableFun1.id hfk) hfu2
  let Body : A → A → Prop := fun u p =>
    betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) (zeroA A) = cFstA A u ∧
    (∀ i : A, ltA A i (cFstA A p) →
      ArithRMStepCode A prog
        (betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) i)
        (betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) (succA A i))) ∧
    betaA A (cFstA A (cSndA A p)) (cSndA A (cSndA A p)) (cFstA A p) = cSndA A u
  have hBody_def : Definable1 A (fun w => Body (cFstA A w) (cSndA A w)) :=
    Definable1.equiv (fun w => by simp only [Body, betaF, fk, fa, fb, fu1, fu2]; rfl)
      (hB0.and (hAllSteps.and hBk))
  have hex_body : Definable1 A (fun u => ∃ p : A, Body u p) :=
    pa_definable1_ex hPA hBody_def
  have hs1 := pa_definable1_exists_encodeRMState (R := R) (P := P) hPA
  have hs2 := pa_definable1_exists_encodeRMState (R := R) (P := P) hPA
  refine Definable2.of_pair hPA (Definable1.equiv (fun u => ?_)
    ((Definable1.comp_fun hs1 (pa_definableFun1_cFst hPA)).and
      ((Definable1.comp_fun hs2 (pa_definableFun1_cSnd hPA)).and hex_body)))
  simp only [ArithRMReachesExistsCode]
  constructor
  · rintro ⟨s₁, s₂, len, a, b, hu1, hu2, h0, hsteps, hk⟩
    refine ⟨⟨s₁, hu1⟩, ⟨s₂, hu2⟩, cPairA A len (cPairA A a b), ?_⟩
    simp only [Body, cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨h0.trans hu1.symm, hsteps, hk.trans hu2.symm⟩
  · rintro ⟨⟨s₁, hu1⟩, ⟨s₂, hu2⟩, p, h0, hsteps, hk⟩
    exact ⟨s₁, s₂, cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p),
      hu1, hu2, h0.trans hu1, hsteps, hk.trans hu2⟩

end RMReachesDefinability

/-- Transport arithmetic registers across an equivalence, retaining the control label. -/
def permuteState {A : Type} {R S P : Nat} (e : Fin R ≃ Fin S)
    (s : ArithRMState A R P) : ArithRMState A S P :=
  ⟨s.pc, s.regs ∘ e.symm⟩

private theorem permute_update {A : Type} {R S : Nat} (e : Fin R ≃ Fin S)
    (regs : Fin R → A) (r : Fin R) (v : A) :
    (fun i => if i = r then v else regs i) ∘ e.symm =
      fun i => if i = e r then v else (regs ∘ e.symm) i := by
  funext i
  simp only [Function.comp_apply, Equiv.symm_apply_eq]

theorem permute_arithmetic_step {A : Type} [L_arith.Structure A] {R S P : Nat}
    (e : Fin R ≃ Fin S) (p : Program (Fin R) (Fin P))
    {s t : ArithRMState A R P}
    (edge : ArithRMStep A p s t) :
    ArithRMStep A (p.rename e (Equiv.refl (Fin P)))
      (permuteState e s) (permuteState e t) := by
  cases read : p s.pc with
  | halt =>
    have same : t = s := by simpa only [ArithRMStep, read] using edge
    subst t
    simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map]
  | jmp dst =>
    simp only [ArithRMStep, read] at edge
    subst t
    simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map]
  | inc r dst =>
    simp only [ArithRMStep, read] at edge
    subst t
    simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map, permute_update]
  | decNZ r z dst =>
    simp only [ArithRMStep, read] at edge
    rcases edge with ⟨empty, rfl⟩ | ⟨value, eq, rfl⟩
    · simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map, empty]
    · simp only [ArithRMStep, Program.rename, permuteState, read, Instruction.map,
        Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact Or.inr ⟨value, eq, by simp [permute_update]⟩

end Turing.RegisterMachine.ModelReachability
