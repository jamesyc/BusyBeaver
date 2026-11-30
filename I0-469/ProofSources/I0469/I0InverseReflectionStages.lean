module
public import I0469.I0InverseReflectionSequence
public import I0469.I0TailCollapseRankMap
public import I0469.I0Theta
public import I0469.I0StableHullIteration

public section
namespace PalomarI0469.I0Witness
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open RelativeHierarchy SetTheoryClosure InverseReflection
open I0451.Logic.ZFModel (RelativeConstructible cumulativeLevel cumulativeLevel_mono relativeConstructibleStage)
open I0451.Logic.SetAssignments (at_iff_mem_kpair CodedElementary)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem restriction_to_lower {X U D T W W' h seed : V} (outer : Restricts X U D T h)
    (inner : Restricts X U W W' seed) (included : W ⊆ D) : h ↾ W = seed := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · rintro edge
    obtain ⟨e,a,ha,b,rfl⟩ := mem_restrict_iff.mp edge
    exact (inner.map_iff ha).mp ((outer.map_iff (included _ ha)).mpr e)
  · intro edge
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function inner.1 _ edge)
    exact kpair_mem_restrict_iff.mpr ⟨(outer.map_iff (included _ ha)).mp ((inner.map_iff ha).mpr edge),ha⟩

/-- A constructible restriction on a fixed stage is an elementary graph
inside L(X) and restricts there to the original proper lower seed. -/
theorem Witness.internal_stage_restriction {height κ W X U seed : V} (w : Witness height κ W X U seed)
    [ (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (d : ConstructiblePoint X)
    (fixed : w.classMap d = d) (contains : X ⊆ d.val)
    (available : ∃ T g, RelativeConstructible X g ∧ Restricts X U d.val T g) :
    ∃ h ∈ d ^ d, CodedElementary d h ∧ (∀ x ∈ d, value h x = w.classMap x) ∧
      (h ↾ (⋃ˢ (carrierPoint X))).val = seed := by
  let Point := ConstructiblePoint X
  obtain ⟨T,g,known,restriction⟩ := available
  let h : Point := ⟨g,known⟩
  have edge (x : Point) (hx : x ∈ d) (y : V) :
      I0451.AssignmentCode.At (fun a b : V => a ∈ b) g x.val y ↔ y = (w.classMap x).val :=
    (restriction.2 x.val hx y).trans ⟨fun atY => (w.classMap_value x y atY).symm,by rintro rfl; exact w.classMap_at x⟩
  have raw : g ∈ d.val ^ d.val := by
    apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function restriction.1)
    rintro y hy
    obtain ⟨x,hit⟩ := mem_range_iff.mp hy
    have hx := (mem_of_mem_functions restriction.1 hit).1
    let a : Point := ⟨x,class_mem d.property hx⟩
    have out := (edge a hx y).mp ((at_iff_mem_kpair g _ _).mpr hit)
    rw [out,← fixed]
    exact (I0451.Identity.Elementary.mem_iff w.classMap_elementary a d).mp hx
  have fn := (class_function_iff h d d).mpr raw
  have coded := coded_elementary_of_class_restriction w.classMap_elementary w.classMap_fixes_naturals fixed raw edge
  have lower : W ⊆ X := by
    rw [w.lowerLevel,w.carrier]
    exact cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ)
  refine ⟨h,fn,class_codedElementary_of_ambient coded,fun x hx => ?_,?_⟩
  · apply Subtype.ext
    have e := (class_entry_iff h x (value h x)).mp (function_value_entry fn hx)
    exact (edge x hx _).mp ((at_iff_mem_kpair g _ _).mpr e)
  · rw [class_restrict_val fn,w.lowerPoint_val]
    exact restriction_to_lower restriction w.restriction (subset_trans lower contains)

/-- Martin roots at an actual covered stage of the normalized map. All
the graphs in the conclusion belong to L(X). -/
theorem Witness.square_roots_on_fixed_stage {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    [ (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (d : ConstructiblePoint X)
    (fixed : w.classMap d = d) (contains : X ⊆ d.val)
    (available : ∃ T g, RelativeConstructible X g ∧ Restricts X U d.val T g)
    (β A B : ConstructiblePoint X) (below : β.val ∈ κ) (aIn : A ∈ d) (bIn : B ∈ d) :
    SquareRootAt d (⋃ˢ carrierPoint X) (⟨κ,class_ordinal X w.criticalOrdinal.toOrdinal⟩ : ConstructiblePoint X)
      β A (w.classMap A) B (⟨seed,w.proper⟩ : ConstructiblePoint X) := by
  let Point := ConstructiblePoint X
  let C := carrierPoint X
  let c : Point := ⟨κ,class_ordinal X w.criticalOrdinal.toOrdinal⟩
  have ord : IsOrdinal c := (class_ordinal_iff c).mpr w.criticalOrdinal
  obtain ⟨h,fn,coded,reads,lower⟩ := w.internal_stage_restriction d fixed contains available
  let γ := w.heightOrdinal.toOrdinal
  have named : (cumulativeLevel c).val = cumulativeLevel κ :=
    TransitiveClass.cumulativeLevel_val γ.succ (Eq.mp (congrArg (RelativeConstructible X) w.carrier) C.property)
      (class_ordinal X) w.criticalOrdinal.toOrdinal (le_of_lt (lt_trans (show w.criticalOrdinal.toOrdinal < γ from w.below) γ.lt_succ))
  have rankIn : cumulativeLevel c ⊆ d := by
    apply (class_subset_iff _ _).mpr
    rw [named]
    have inc : cumulativeLevel κ ⊆ X := by
      rw [w.carrier]
      exact cumulativeLevel_mono (le_of_lt (lt_trans (show w.criticalOrdinal.toOrdinal < γ from w.below) γ.lt_succ))
    exact subset_trans inc contains
  have inX : κ ∈ X := by
    rw [w.carrier]
    exact cumulativeLevel_mono (le_of_lt γ.lt_succ) κ (w.lowerLevel ▸ w.moves_lower.1)
  have inside : c ∈ d := contains _ inX
  have ν := (class_ordinal_iff (w.classMap c)).mp ((SetTheoryMap.relation w.classMap_elementary IsOrdinal.defined ![c]).mp ord)
  have le := w.ordinal_le_image w.criticalOrdinal.toOrdinal ν.toOrdinal (w.classMap_at c)
  have moves : c ∈ w.classMap c := by
    apply lt_of_le_of_ne le
    intro eq
    have same : (w.classMap c).val = κ := (congrArg Ordinal.val eq).symm
    have atC := w.classMap_at c
    rw [same] at atC
    exact w.movesCritical atC
  have before (u : Point) (hu : u ∈ c) : value h u = u ∧ w.classMap u = u := by
    have same : w.classMap u = u := Subtype.ext (w.classMap_value u u.val (w.fixesBelow u.val hu))
    have trX : IsTransitive X := w.carrier.symm ▸ RankStage.level_transitive γ.succ
    have inD : u ∈ d := contains u.val (trX.transitive κ inX u.val hu)
    exact ⟨(reads u inD).trans same,same⟩
  have lowIn : h ↾ (⋃ˢ C) ∈ d := by
    change (h ↾ (⋃ˢ C)).val ∈ d.val
    rw [lower]
    exact contains _ (w.seed_mem_carrier closed)
  have eq : h ↾ (⋃ˢ C) = (⟨seed,w.proper⟩ : Point) := Subtype.ext lower
  exact eq ▸ square_root_of_restriction w.classMap_elementary fixed w.classMap_lower fn coded reads lowIn rankIn ord inside moves
    before below aIn bIn

/-- The coverage premise for the original proper map is automatic below
the constructible Θ. This yields the initial inverse system on each
fixed stage there. -/
theorem Witness.initial_inverse_system_below_theta {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) [ (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (dc : InternalChoice.PointedDC (ConstructiblePoint X)) :
    ∃ θ : ConstructiblePoint X, CarrierTheta (carrierPoint X) θ ∧
      ∀ (α : Ordinal V), α.val ∈ θ.val → MapAt X U α.val α.val →
      ∀ β : ConstructiblePoint X, β.val ∈ κ →
        let d := relativeConstructibleStage (carrierPoint X) (⟨α,class_ordinal X α⟩ : ConstructiblePoint X)
        let c : ConstructiblePoint X := ⟨κ,class_ordinal X w.criticalOrdinal.toOrdinal⟩
        ∃ δ : Ordinal (ConstructiblePoint X), β ∈ δ.val ∧ δ.val ⊆ c ∧
          ∃ cuts maps J, δ.val = ⋃ˢ range cuts ∧ (∀ n ∈ (ω : ConstructiblePoint X), CriticalFactor d (znth cuts n) (znth maps n)) ∧
            J ∈ d ^ cumulativeLevel δ.val ∧
            (∀ x ∈ cumulativeLevel δ.val, ∀ y, (⟨x,y⟩ₖ : ConstructiblePoint X) ∈ J ↔ InverseValue d maps x y) ∧
            ∀ x ∈ cumulativeLevel δ.val, ∀ y ∈ cumulativeLevel δ.val,
              (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y) := by
  let Point := ConstructiblePoint X
  let C := carrierPoint X
  obtain ⟨θ,_,least,_,_,_,_,_,covered⟩ := w.theta_and_restrictions closed
  refine ⟨θ,least,fun α small fixed β before => ?_⟩
  let a : Point := ⟨α,class_ordinal X α⟩
  let d := relativeConstructibleStage C a
  let c : Point := ⟨κ,class_ordinal X w.criticalOrdinal.toOrdinal⟩
  let γ := w.heightOrdinal.toOrdinal
  have tr : IsTransitive X := w.carrier.symm ▸ RankStage.level_transitive γ.succ
  have raw : d.val = relativeConstructibleStage X α.val :=
    TransitiveClass.stage_val C tr (class_ordinal X) (definableSubsets_val (P := RelativeConstructible X)) α
  have contains : X ⊆ d.val := by
    rw [raw]
    intro x hx
    have base : X ∈ relativeConstructibleStage X (∅ : V) := (stage_zero X).symm ▸
      TransitiveClosure.self_subset_transClosure (x := ({X} : V)) X (by simp)
    exact (stages_transitive X α).transitive X (stages_subset X (bot_le : (⊥ : Ordinal V) ≤ α) X base) x hx
  have mapD : w.classMap d = d := fixes_constructible_stage w.classMap_elementary w.classMap_carrier (Subtype.ext (w.classMap_value a _ fixed))
  have available : ∃ T g, RelativeConstructible X g ∧ Restricts X U d.val T g := raw.symm ▸ covered α small
  have kOrd := (class_ordinal_iff c).mpr w.criticalOrdinal
  have rankBound : cumulativeLevel c ⊆ d := by
    have level : (cumulativeLevel c).val = cumulativeLevel κ :=
      TransitiveClass.cumulativeLevel_val γ.succ (Eq.mp (congrArg (RelativeConstructible X) w.carrier) C.property)
        (class_ordinal X) w.criticalOrdinal.toOrdinal (le_of_lt (lt_trans (show w.criticalOrdinal.toOrdinal < γ from w.below) γ.lt_succ))
    apply (class_subset_iff _ _).mpr
    rw [level]
    exact subset_trans (cumulativeLevel_mono (le_of_lt (lt_trans (show w.criticalOrdinal.toOrdinal < γ from w.below) γ.lt_succ)))
      (Eq.mp (congrArg (fun Z : V => Z ⊆ d.val) w.carrier) contains)
  have cIn : c ∈ d := contains κ (by rw [w.carrier]; exact cumulativeLevel_mono (le_of_lt γ.lt_succ) κ (w.lowerLevel ▸ w.moves_lower.1))
  exact inverse_limit_of_critical_factors kOrd.toOrdinal rankBound dc before fun b hb =>
    (w.square_roots_on_fixed_stage closed d mapD contains available b c c hb cIn cIn).factor

end PalomarI0469.I0Witness
