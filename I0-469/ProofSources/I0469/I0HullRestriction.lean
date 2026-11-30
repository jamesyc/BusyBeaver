module
public import I0469.I0ConstructibleRestriction
public import I0469.ConstructibleDefinableHull
public import I0469.SmallStageCharts
public import I0469.ClassRankAbsoluteness

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible cumulativeLevel cumulativeLevel_mono)
open RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The proper map has a graph in the constructible model on the hull
generated in a stage by the carrier and the finite ordinal parameter. -/
theorem Witness.constructible_hull_restriction {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∀ s p : ConstructiblePoint X, IsTransitive s → carrierPoint X ∈ s → p ∈ s →
      let D := insert p (insert (carrierPoint X) (carrierPoint X))
      let H := definableHull D s
      ∃ g : ConstructiblePoint X, Restricts X U H.val (w.classMap H).val g.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  intro s p transitive carrierIn paramIn
  let C := carrierPoint X
  let D := insert p (insert C C)
  let H := definableHull D s
  let γ := w.heightOrdinal.toOrdinal
  let heightPoint : Point := ⟨height, class_ordinal X γ⟩
  let inner := ((class_ordinal_iff heightPoint).mpr w.heightOrdinal).toOrdinal
  have innerClosed : RankStatement.SuccClosed inner := by
    intro a ha
    let b := ((class_ordinal_iff a.val).mp a.ordinal).toOrdinal
    have raw : b.succ.val ∈ height := closed b (show b < γ from ha)
    have shape : b.val = a.val.val := rfl
    rw [Ordinal.succ_val, shape] at raw
    change a.succ.val.val ∈ height
    simpa only [Ordinal.succ_val, TransitiveClass.succ_val] using raw
  have ambientRank : RelativeConstructible X (cumulativeLevel (γ.succ : V)) := w.carrier ▸ C.property
  let index : Point := ⟨γ.succ.val, class_ordinal X γ.succ⟩
  have indexRead : inner.succ.val = index := Subtype.ext (by
    rw [Ordinal.succ_val, TransitiveClass.succ_val] <;> rfl)
  have rankRead : C = cumulativeLevel inner.succ.val := by
    apply Subtype.ext
    rw [indexRead]
    have value : (cumulativeLevel index).val = cumulativeLevel (γ.succ : V) :=
      TransitiveClass.cumulativeLevel_val γ.succ ambientRank (class_ordinal X) γ.succ le_rfl
    exact w.carrier.trans value.symm
  have innerNaturals : (ω : Point) ⊆ cumulativeLevel inner.val := by
    apply (class_subset_iff _ _).mpr
    change (ω : Point).val ⊆ (cumulativeLevel heightPoint).val
    have value : (cumulativeLevel heightPoint).val = cumulativeLevel height :=
      TransitiveClass.cumulativeLevel_val γ.succ ambientRank (class_ordinal X) γ (le_of_lt γ.lt_succ)
    rw [class_omega_val, value]
    exact w.naturals_below_height
  have naturalsIn : (ω : Point) ⊆ C := rankRead.symm ▸
    subset_trans innerNaturals (cumulativeLevel_mono (le_of_lt inner.lt_succ))
  have zero : (0 : Point) ∈ C := naturalsIn _ zero_mem_ω
  have one : (1 : Point) ∈ C := naturalsIn _ (ofNat_mem_ω 1)
  obtain ⟨square, squareFn, squareOnto⟩ := RankStage.class_carrier_square C γ closed w.naturals_below_height w.carrier
  obtain ⟨tuples, tupleFn, tupleOnto⟩ := carrier_enumerates_finite_sequences γ closed w.naturals_below_height ambientRank
  have same : (⟨cumulativeLevel (γ.succ : V), ambientRank⟩ : Point) = C := Subtype.ext w.carrier.symm
  obtain ⟨t, tFn, tOnto⟩ := tuple_chart_from_pairs zero naturalsIn squareFn squareOnto (same ▸ tupleFn) (same ▸ tupleOnto)
  have fits : D ⊆ s := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact paramIn
    · rcases mem_insert.mp ha with rfl | ha
      · exact carrierIn
      · exact transitive.transitive C carrierIn a ha
  have carrierTransitive : IsTransitive C := by
    apply (TransitiveClass.transitive_iff C).mpr
    change IsTransitive X
    rw [w.carrier]
    exact RankStage.level_transitive γ.succ
  obtain ⟨base, baseFn, baseOnto⟩ := initial_chart_from_pairs carrierTransitive zero one SetTheory.one_ne_zero squareFn squareOnto
  rw [stage_zero_of_transitive carrierTransitive] at baseFn baseOnto
  obtain ⟨params, pFn, pOnto⟩ := carrier_chart_insert (added := p) zero one SetTheory.one_ne_zero
    squareFn squareOnto baseFn baseOnto
  obtain ⟨chart, chartFn, chartOnto⟩ := definableHull_carrier_cover inner innerClosed innerNaturals rankRead fits
    (show p ∈ D from mem_insert.mpr (.inl rfl)) pFn pOnto squareFn squareOnto tFn tOnto
  obtain ⟨_, g, known, restriction⟩ := w.covered_restriction closed chart.property ((class_function_iff chart C H).mp chartFn)
    ((class_range_val chart).symm.trans (congrArg Subtype.val chartOnto))
  have fitsRange : range g ⊆ (w.classMap H).val := by
    intro y hy
    obtain ⟨a, entry⟩ := mem_range_iff.mp hy
    have ha := (mem_of_mem_functions restriction.1 entry).1
    exact (w.map_mem_iff (class_mem H.property ha) H.property ((restriction.map_iff ha).mpr entry) (w.classMap_at H)).mp ha
  exact ⟨⟨g, known⟩, mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function restriction.1) fitsRange,
    restriction.2⟩

/-- Fixing the stage and its ordinal parameter fixes the hull as a set. -/
theorem Witness.classMap_fixes_definable_hull {height κ W X U graph : V}
    (w : Witness height κ W X U graph) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {s p : ConstructiblePoint X} (stage : w.classMap s = s) (param : w.classMap p = p) :
    let C := carrierPoint X
    let H := definableHull (insert p (insert C C)) s
    w.classMap H = H := by
  let C := carrierPoint X
  let j := w.classMap
  have mapsInsert (a b : ConstructiblePoint X) : j (insert a b) = insert (j a) (j b) :=
    SetTheoryMap.preservesFunction w.classMap_elementary insert.defined ![a, b]
  have mapped := SetTheoryMap.preservesFunction w.classMap_elementary definableHull_defines ![insert p (insert C C), s]
  change j (definableHull (insert p (insert C C)) s) = definableHull (j (insert p (insert C C))) (j s) at mapped
  simpa only [mapsInsert, w.classMap_carrier, stage, param, j, C] using mapped

end PalomarI0469.I0Witness
