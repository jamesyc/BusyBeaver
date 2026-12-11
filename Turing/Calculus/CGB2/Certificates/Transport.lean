module
public import Turing.Calculus.CGB2.Certificates.Theory
public import Turing.Theory.ZF.Independence.Theory.Refutation
@[expose] public section

namespace Turing.Calculus.CGB2.Certificates.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Arithmetic.Interpretation Turing.Halting

noncomputable abbrev setTheory (premises : List Nat) := theory ℒₛₑₜ premises idFn
noncomputable abbrev arithmeticTheory (premises : List Nat) (ι : Interp ℒₛₑₜ) :=
  theory ℒₒᵣ premises (kaxFn ι)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (premises : List Nat) (ι : Interp ℒₛₑₜ)

theorem certificate_kax (s witness : V) :
    (certificateFormula premises (kaxFn ι)).val.Evalb ![s,witness] ↔
      (certificateFormula premises idFn).val.Evalb ![kax ι s,witness] := by
  rw [(certificate_defined premises (kaxFn ι)).iff,
    (certificate_defined premises idFn).iff]
  rfl

/-- The same native certificate admits the interpreted arithmetic axiom
and its set-language translation, with the same Craig padding. -/
theorem axiomStep : AxStep ι (arithmeticTheory premises ι) (setTheory premises) V := by
  intro p hp ε he
  obtain ⟨s, _, n, _, rfl, hs, hssh, _, checked⟩ :=
    (Turing.CertifiedTheory.paddedAxiom_iff ℒₒᵣ (certificates premises (kaxFn ι)) p).mp hp
  have hK : IsFormula ℒₛₑₜ (kax ι s) := kax_formula ι hs
  have hv : IsFormula ℒₛₑₜ (qqVerums n : V) := IsSemiformula.qqVerums n
  have hKsh : shift ℒₛₑₜ (kax ι s) = kax ι s := kax_shift ι hs hssh
  have hq : kax ι s ^⋏ qqVerums n ∈ (setTheory premises).Δ₁Class (V := V) := by
    refine (Turing.CertifiedTheory.paddedAxiom_iff ℒₛₑₜ (certificates premises idFn) _).mpr
      ⟨kax ι s, (lt_K!_left _ _).le, n,
        le_trans (le_qqVerums n) (lt_K!_right _ _).le, rfl, hK, hKsh, ?_,
        (certificate_kax premises ι s n).mp checked⟩
    simp [hK.isUFormula, hv.isUFormula, hKsh, Turing.Halting.shift_verums]
  have hM : IsFormula ℒₛₑₜ (markAt ι ε) := markAt_semiformula ι he
  have hJ : IsFormula ℒₛₑₜ (J ι ε 0 s) := J_semiformula ι 0 s hs ε he
  have hS : IsFormulaSet ℒₛₑₜ
      (insert (neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 s) (0 : V))) :=
    pair_formulaSet (IsSemiformula.neg_iff.mpr hM) hJ
  have hJs := derivable_of_kax' ι hs he (derivable_of_padded hK hv hS hq)
  rw [J_and hs.isUFormula (IsSemiformula.qqVerums (n := 0) n).isUFormula, J_verums]
  have hJv : IsFormula ℒₛₑₜ (J ι ε 0 s ^⋏ qqVerums n) := by simp [hJ, hv]
  have hT : IsFormulaSet ℒₛₑₜ (insert (neg ℒₛₑₜ (markAt ι ε))
      (insert (J ι ε 0 s ^⋏ qqVerums n) (0 : V))) :=
    pair_formulaSet (IsSemiformula.neg_iff.mpr hM) hJv
  refine Derivable.and_m (p := J ι ε 0 s) (q := qqVerums n) (by simp)
    ?_ (derivable_verums hT n)
  refine Derivable.wk (insert_formulaSet hJ hT) ?_ hJs
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · simp
  · rcases mem_bitInsert_iff.mp hy with rfl | hy
    · simp
    · simp at hy

theorem refutation (facts : InterpFacts ι (setTheory premises))
    (marker : setTheory premises ⊢ markAx ι)
    (proof : Bootstrapping.Provable (arithmeticTheory premises ι) (^⊥ : V)) :
    Bootstrapping.Provable (setTheory premises) (^⊥ : V) := by
  obtain ⟨x, hx⟩ := stage_one (arithmeticTheory premises ι) facts (axiomStep premises ι) proof
  have existsMarker : Derivable (setTheory premises)
      (insert (^∃ (markAt ι (^#0 : V))) (0 : V)) := by
    have h := tprovable_iff_provable.mp (internal_provable_of_outer_provable (V := V) marker)
    have h' := internal_provable_iff_internal_derivable.mp h
    simpa [markAt_bvar, markAx, Sentence.quote_def, emptyset_def, tmpl_val, tq_eq] using h'
  exact refute_of_mark' ι existsMarker hx

end Turing.Calculus.CGB2.Certificates.Theory
