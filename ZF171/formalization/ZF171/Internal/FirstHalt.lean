module

public import ZF171.Internal.ArithInterface
public import ZF171.Bridge

/-! Extract the last active configuration of an arithmetic halting history.
The least-number argument takes place in each PA model. Its index need not
be a standard external natural number. -/

@[expose] public section

namespace ZF171.Internal
open _root_.FirstOrder _root_.FirstOrder.Language Turing.Machine.Binary.Terminal Turing.Arithmetic.Model Turing.Arithmetic.Model.BinaryHistory
open ZF171.Verification

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

noncomputable def scannedCode (A : Type) [L_arith.Structure A] (z : A) : A :=
  cFstA A (cSndA A (cSndA A z))

include hPA

private theorem next_state {z z' : A} (hs : ArithStepA A candidate z z')
    (active : cFstA A z ≠ zeroA A) :
    ∃ (q : Fin 171) (b : Bool), cFstA A z = ofNatA A (q.val+1) ∧
      scannedCode A z = ofNatA A (if b then 1 else 0) ∧
      cFstA A z' = ofNatA A (stateToNat (candidate.trans q b).next) := by
  rcases hs with h | ⟨q,b,hq,hb,hstep⟩
  · exact (active h.1).elim
  · refine ⟨q,b,hq,hb,?_⟩
    dsimp only at hstep
    cases hd : (candidate.trans q b).dir <;> rw [hd] at hstep <;> rw [hstep, cFstA, pa_cUnpair_cPair hPA]

private theorem accepts_at_halt_arm {z z' : A} (hs : ArithStepA A candidate z z')
    (active : cFstA A z ≠ zeroA A) (stopped : cFstA A z' = zeroA A) :
    cFstA A z = ofNatA A 121 ∧ scannedCode A z = zeroA A := by
  obtain ⟨q,b,hq,hb,hn⟩ := next_state hPA hs active
  have undef : (candidate.trans q b).next = none := by
    cases he : (candidate.trans q b).next with
    | none => rfl
    | some w =>
      rw [he] at hn
      exact ((basicLaws_of_model hPA).succ_ne_zero _ (hn.symm.trans stopped)).elim
  have tableNone : table q b = none := by
    rw [table_eq_port]
    simp [portAction,undef]
  obtain ⟨rfl,rfl⟩ := (halt_iff_control _ _).mp tableNone
  exact ⟨hq,hb⟩

/-- The first zero-state β entry has an active predecessor. At that predecessor
the table reads state 120 and bit zero, with active states stored offset by one. -/
theorem exists_pre_halt_of_sigma1 (h : A ⊨ sigma1Halts candidate) :
    ∃ a b stop : A,
      betaA A a b (zeroA A) = initZConfigA A ∧
      (∀ i : A, ltA A i stop → ArithStepA A candidate (betaA A a b i) (betaA A a b (succA A i))) ∧
      (∀ i : A, leA A i stop → cFstA A (betaA A a b i) ≠ zeroA A) ∧
      cFstA A (betaA A a b stop) = ofNatA A 121 ∧ scannedCode A (betaA A a b stop) = zeroA A := by
  obtain ⟨k,a,b,z,⟨hi,hedges,hk⟩,hz⟩ := (realize_sigma1Halts hPA candidate).mp h
  let P := fun i => cFstA A (betaA A a b i) = zeroA A
  have hβ : DefinableFun1 A (fun i => betaA A a b i) :=
    DefinableFun1.app2 (g := modA A) (pa_definableFun2_mod hPA) (DefinableFun1.const a)
      (DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))
  have hP : Definable1 A P := Definable1.eq_const_right
    (DefinableFun1.comp (pa_definableFun1_cFst hPA) hβ)
  have hPk : P k := by simpa [P,hk] using hz
  obtain ⟨first,hfirst,minimal⟩ := pa_least_number hPA hP ⟨k,hPk⟩
  have nzero : ¬ P (zeroA A) := by
    change cFstA A (betaA A a b (zeroA A)) ≠ zeroA A
    rw [hi,initZConfigA,cFstA,pa_cUnpair_cPair hPA]
    exact (basicLaws_of_model hPA).succ_ne_zero _
  rcases pa_cases hPA first with rfl | ⟨stop,rfl⟩
  · exact (nzero hfirst).elim
  · have active (i : A) (hi : leA A i stop) : ¬ P i :=
      minimal i ((pa_lt_succ_iff_le hPA).mpr hi)
    have hsl : ltA A stop (succA A stop) := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)
    have hsk : ltA A stop k := by
      rcases pa_lt_trichotomy hPA k (succA A stop) with hlt | he | hlt
      · exact (minimal _ hlt hPk).elim
      · simpa only [he] using hsl
      · exact pa_lt_trans hPA hsl hlt
    refine ⟨a,b,stop,hi,fun i hlt => hedges i (pa_lt_trans hPA hlt hsk),active,?_⟩
    exact accepts_at_halt_arm hPA (hedges stop hsk) (active _ (pa_le_refl hPA _)) hfirst

end ZF171.Internal
