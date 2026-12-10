module
public import Turing.Arithmetic.Interpretation.Companion
@[expose] public section


namespace Turing.Arithmetic.Interpretation.Companion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable (ι : Interp Target) {U : Theory Target} [U.Δ₁]
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem insert_formulaSet {p gamma : M} (pFormula : IsFormula Target p)
    (context : IsFormulaSet Target gamma) : IsFormulaSet Target (insert p gamma) := by
  intro q member
  rcases mem_bitInsert_iff.mp member with rfl | rest
  · exact pFormula
  · exact context q rest

theorem derive_verums {gamma : M} (context : IsFormulaSet Target gamma) (n : M) :
    Derivable U (insert (qqVerums n) gamma) := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero =>
    simpa using Derivable.verum (T := U) (insert_formulaSet (by simp) context) (by simp)
  | succ k previous =>
    rw [qqVerums_succ]
    have wellFormed : IsFormula Target (qqVerums k : M) := IsSemiformula.qqVerums k
    have joined := insert_formulaSet (show IsFormula Target (^⊤ ^⋏ qqVerums k : M) by simp) context
    refine Derivable.and_m (p := ^⊤) (q := qqVerums k) (by simp) ?_ ?_
    · exact Derivable.verum (insert_formulaSet (by simp) joined) (by simp)
    · refine Derivable.wk (insert_formulaSet wellFormed joined) ?_ previous
      intro q member
      rcases mem_bitInsert_iff.mp member with rfl | old <;> simp [*]
  | hP => definability

theorem axiomStep [RelationalLanguage Target M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : AxStep ι (theory ι U) U M := by
  intro p member marker term
  obtain ⟨s,_,w,_,rfl,valid,_,_,certificate⟩ :=
    (Turing.Arithmetic.Craig.paddedAxiom_iff (certificates ι U) p).mp member
  have checked : Proof U w (kax ι s) :=
    (certificate_defined ι U (M := M)).df ![s,w] |>.mp certificate
  have left : Derivable U (insert (kax ι s) (0 : M)) :=
    Provable.toDerivable ⟨w,checked⟩
  let negative := neg Target (markAt ι marker)
  let translated := J ι marker 0 s
  have markFormula : IsFormula Target (markAt ι marker) :=
    markAt_semiformula ι term
  have notMark : IsFormula Target negative := IsSemiformula.neg_iff.mpr markFormula
  have bodyFormula : IsFormula Target translated := J_semiformula ι 0 s valid marker term
  have frame := pair_formulaSet notMark bodyFormula
  have inContext :
      Derivable U (insert (kax ι s) (insert negative (insert translated (0 : M)))) := by
    refine Derivable.wk (insert_formulaSet (kax_formula ι valid) frame) ?_ left
    intro a ha
    simp only [mem_bitInsert_iff, not_mem_zero, or_false] at ha
    exact mem_bitInsert_iff.mpr (Or.inl ha)
  have premise : Derivable U (insert negative (insert translated (0 : M))) :=
    derivable_of_kax' ι valid term inContext
  have pad : IsFormula Target (qqVerums w : M) := IsSemiformula.qqVerums w
  rw [J_and valid.isUFormula (IsSemiformula.qqVerums (n := 0) w).isUFormula, J_verums]
  change Derivable U (insert negative (insert (translated ^⋏ qqVerums w) (0 : M)))
  have paddingContext : IsFormulaSet Target (insert negative (insert (translated ^⋏ qqVerums w) (0 : M))) :=
    pair_formulaSet notMark (by simp [bodyFormula,pad])
  have bodyMember : translated ^⋏ qqVerums w ∈ (insert negative (insert (translated ^⋏ qqVerums w) (0 : M))) :=
    mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl)))
  refine Derivable.and_m (p := translated) (q := qqVerums w) bodyMember
    ?_ (derive_verums (U := U) paddingContext w)
  refine Derivable.wk (insert_formulaSet bodyFormula paddingContext) ?_ premise
  intro a ha
  simp only [mem_bitInsert_iff,not_mem_zero,or_false] at ha
  rcases ha with rfl | rfl
  · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl)))
  · exact mem_bitInsert_iff.mpr (Or.inl rfl)


/-- Internalize a proof that a marker has a witness in the target theory. -/
theorem marker_sequent (proof : U ⊢ ∃¹ ι.mark) :
    Derivable U (insert (^∃ (markAt ι (^#0 : M))) (0 : M)) := by
  have one : markAt ι (^#0 : M) = ⌜ι.mark⌝ := by
    unfold markAt
    have valid : IsSemiformula Target 1 (tq ι.mark : M) := by simpa using tq_semiformula (V := M) ι.mark
    rw [show subst Target (^#0 ∷ (0 : M)) (tq ι.mark : M) = (tq ι.mark : M) from
      subst_eq_self valid (by rw [show (1 : M) = 0 + 1 by simp]; simp) (fun i hi => by
        rcases lt_one_iff_eq_zero.mp hi with rfl; simp)]
    exact tq_eq _
  have h := internal_provable_iff_internal_derivable.mp
    (tprovable_iff_provable.mp (internal_provable_of_outer_provable (V := M) proof))
  simpa [one,Sentence.quote_def,emptyset_def,tmpl_val,tq_eq] using h

/-- A proof that the marker is inhabited closes the refutation even when that sentence
is a theorem of the target rather than one of its stated axioms. -/
theorem refutation [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [RelationalLanguage Target M]
    (facts : InterpFacts ι U)
    (inhabited : Derivable U (insert (^∃ (markAt ι (^#0 : M))) (0 : M)))
    (proof : Bootstrapping.Provable (theory ι U) (^⊥ : M)) : Bootstrapping.Provable U (^⊥ : M) := by
  obtain ⟨x,hx⟩ := stage_one (theory ι U) facts (axiomStep ι) proof
  exact refute_of_marker_proof ι inhabited hx

end Turing.Arithmetic.Interpretation.Companion
