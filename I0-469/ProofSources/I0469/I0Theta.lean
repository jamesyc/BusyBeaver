module
public import I0469.CarrierTheta
public import I0469.I0BoundedElementarity
public import I0469.I0ConstructibleRestriction
public import I0469.ConstructibleMapOperations
public import I0469.SmallStageCharts

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open RelativeHierarchy
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (At_definable at_iff_mem_kpair PreservesSatisfaction preservesSatisfaction_defines)
open I0451.Logic.ZFModel (RelativeConstructible relativeConstructible_defines relativeConstructibleStage
  relativeConstructibleStage_defines cumulativeLevel cumulativeLevel_mono)
open MembershipFormula (lower)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The proper map fixes the least ordinal outside the carrier's
surjective reach. Below it, each whole stage has a restriction in the
constructible class. -/
theorem Witness.theta_and_restrictions {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∃ (θ : ConstructiblePoint X) (g : V), CarrierTheta (carrierPoint X) θ ∧ θ.val ≠ ∅ ∧
      (∀ α : Ordinal V, α.val ∈ θ.val → α.succ.val ∈ θ.val) ∧ MapAt X U θ.val θ.val ∧
      Restricts X U θ.val θ.val g ∧
      (∀ a ∈ relativeConstructibleStage X θ.val, ∃ α ∈ θ.val, a ∈ relativeConstructibleStage X α) ∧
      ∀ α : Ordinal V, α.val ∈ θ.val →
        ∃ B g, RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X α.val) B g := by
  letI := class_zf X
  let C := carrierPoint X
  obtain ⟨θ, least, unique⟩ := carrierTheta_exists_unique C
  let γ := w.heightOrdinal.toOrdinal
  have naturals := w.naturals_below_height
  have belowX (a : V) (ha : a ∈ (ω : V)) : a ∈ X :=
    w.carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ) a (naturals a ha)
  obtain ⟨square, paired, onto⟩ := RankStage.class_carrier_square C γ closed naturals w.carrier
  have naturalIn : (ω : ConstructiblePoint X) ⊆ C :=
    fun a ha => belowX a.val
      (class_omega_val (X := X) ▸ (show a.val ∈ (ω : ConstructiblePoint X).val from ha))
  have zero : (0 : ConstructiblePoint X) ∈ C := naturalIn _ zero_mem_ω
  have one : (1 : ConstructiblePoint X) ∈ C := naturalIn _ (ofNat_mem_ω 1)
  obtain ⟨nonempty, limit⟩ := carrierTheta_succClosed least zero one SetTheory.one_ne_zero paired onto
  have nonzero : θ.val ≠ ∅ := fun equal =>
    nonempty (Subtype.ext (equal.trans (TransitiveClass.empty_val (P := RelativeConstructible X)).symm))
  have closedTheta (α : Ordinal V) (inside : α.val ∈ θ.val) : α.succ.val ∈ θ.val := by
    let a : ConstructiblePoint X := ⟨α, class_ordinal X α⟩
    let β := ((class_ordinal_iff a).mpr α.ordinal).toOrdinal
    have stepped := limit β (show β < least.1.toOrdinal from inside)
    have read : β.succ.val.val = α.succ.val := by
      rw [Ordinal.succ_val, TransitiveClass.succ_val, Ordinal.succ_val] <;> rfl
    exact read ▸ (show β.succ.val.val ∈ θ.val from stepped)
  have ordinal : IsOrdinal θ.val := (class_ordinal_iff θ).mp least.1
  have notSuccessor : θ.val ≠ SetTheory.succ (⋃ˢ θ.val) := by
    intro proposed
    have initial : ⋃ˢ θ.val ∈ θ.val :=
      Eq.mpr (congrArg (fun A : V => ⋃ˢ θ.val ∈ A) proposed) (mem_succ_self _)
    have next := closedTheta (ordinal.of_mem initial).toOrdinal initial
    have same : (ordinal.of_mem initial).toOrdinal.succ.val = θ.val := proposed.symm
    exact mem_irrefl θ.val (Eq.mp (congrArg (fun x : V => x ∈ θ.val) same) next)
  have exhausts : ∀ a ∈ relativeConstructibleStage X θ.val, ∃ α ∈ θ.val, a ∈ relativeConstructibleStage X α :=
    fun a ha => (mem_stage_limit X ordinal.toOrdinal nonzero notSuccessor a).mp ha
  have carrierFixed : w.classMap C = C := w.classMap_carrier
  have moved := (SetTheoryMap.relation w.classMap_elementary carrierTheta_defines
    (![C, θ] : Fin 2 → ConstructiblePoint X)).mp least
  change CarrierTheta (w.classMap C) (w.classMap θ) at moved
  rw [carrierFixed] at moved
  have fixed := unique (w.classMap θ) moved
  have fixedAt : MapAt X U θ.val θ.val := by
    have mapped := w.classMap_at θ
    rwa [fixed] at mapped
  obtain ⟨B, g, restriction⟩ := w.set_restriction (fun _ hx => class_mem θ.property hx)
  have rangeBound : range g ⊆ θ.val := by
    intro y hy
    obtain ⟨x, entry⟩ := mem_range_iff.mp hy
    have inside := (mem_of_mem_functions restriction.1 entry).1
    have mapped := (restriction.map_iff inside).mpr entry
    exact (w.map_mem_iff (class_mem θ.property inside) θ.property mapped fixedAt).mp inside
  have function : g ∈ θ.val ^ θ.val := mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function restriction.1) rangeBound
  refine ⟨θ, g, least, nonzero, closedTheta, fixedAt, ⟨function, restriction.2⟩, exhausts, fun α ha => ?_⟩
  let β : ConstructiblePoint X := ⟨α.succ, class_ordinal X α.succ⟩
  rcases least.2.2 β (closedTheta α ha) with zero | ⟨f, fn, onto⟩
  · have invalid : (α : V) ∈ (∅ : V) :=
      ((congrArg Subtype.val zero).trans class_empty_val) ▸ mem_succ_self (α : V)
    exact (not_mem_empty invalid).elim
  · obtain ⟨p, known, enumerates, exactRange⟩ :=
      carrier_enumerates_small_stage γ α α.succ (le_of_lt α.lt_succ) closed naturals w.carrier f
        ((class_function_iff f C β).mp fn) ((class_range_val f).symm.trans (congrArg Subtype.val onto))
    exact w.covered_restriction closed known enumerates exactRange


local notation "E" => (fun (a b : V) => a ∈ b)

/-- Read a value from the image of a constructible stage restriction.
Compatible restrictions give a single value below the ordinal bound. -/
@[expose] def IteratedMapAt (X U bound a y : V) : Prop :=
  ∃ α ∈ bound, a ∈ relativeConstructibleStage X α ∧ ∃ B g q,
    RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X α) B g ∧
    MapAt X U g q ∧ At E q a y

private theorem restrictedMap_definable (X U : V) : ℒₛₑₜ-relation₃[V] (Restricts X U) := by
  let args : Fin 5 → SetTheorySemiterm V 3 := ![&X, &U, #0, #1, #2]
  refine ⟨(Rew.embSubsts args) ▹ I0Theory.ultrapowerRestrictionDef, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have values : Semiterm.val v id ∘ args = ![X, U, v 0, v 1, v 2] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  rw [values]
  exact restriction_eval X U (v 0) (v 1) (v 2)

theorem iteratedMapAt_definable (X U bound : V) : ℒₛₑₜ-relation[V] (IteratedMapAt X U bound) := by
  have restricts := restrictedMap_definable X U
  have stage := (relativeConstructibleStage_defines (V := V)).to_definable
  have constructible := (relativeConstructible_defines (V := V)).to_definable
  have image := map_at_definable X U
  have edge := At_definable (V := V)
  unfold IteratedMapAt
  definability

private theorem Witness.image_restriction_on_stage {height κ W X U graph α B g q : V}
    (w : Witness height κ W X U graph) (ordinal : IsOrdinal α) (known : RelativeConstructible X g)
    (old : Restricts X U (relativeConstructibleStage X α) B g) (maps : MapAt X U g q) :
    ∃ β γ : Ordinal V, ordinal.toOrdinal ≤ β ∧ MapAt X U α β ∧ MapAt X U β γ ∧
      q ∈ relativeConstructibleStage X γ ^ relativeConstructibleStage X β ∧
      PreservesSatisfaction (relativeConstructibleStage X β) (relativeConstructibleStage X γ) q := by
  letI := class_zf X
  obtain ⟨b, h, bOrd, ordinalImage, mapsStage, reference, elementarity⟩ :=
    (stage_graphs X U).mp w.stages α ordinal
  obtain ⟨c, _, cOrd, nextOrdinal, nextStage, _, _⟩ := (stage_graphs X U).mp w.stages b bOrd
  have same : g = h := subset_antisymm (old.subset_of_domain reference (subset_refl _))
    (reference.subset_of_domain old (subset_refl _))
  let S : ConstructiblePoint X := ⟨relativeConstructibleStage X α, stage_in_class X ordinal.toOrdinal⟩
  let T : ConstructiblePoint X := ⟨relativeConstructibleStage X b, stage_in_class X bOrd.toOrdinal⟩
  let p : ConstructiblePoint X := ⟨g, known⟩
  have graphFn : g ∈ relativeConstructibleStage X b ^ relativeConstructibleStage X α := same.symm ▸ reference.1
  have graphElementary : PreservesSatisfaction (relativeConstructibleStage X α) (relativeConstructibleStage X b) g :=
    same.symm ▸ elementarity
  have original : p ∈ T ^ S := (class_function_iff p S T).mpr graphFn
  have internal : PreservesSatisfaction S T p := class_preservesSatisfaction_of_ambient graphElementary
  have jfn := w.classMap_function original
  have jTruth : PreservesSatisfaction (w.classMap S) (w.classMap T) (w.classMap p) :=
    (SetTheoryMap.relation w.classMap_elementary preservesSatisfaction_defines ![S, T, p]).mp internal
  have fn := (class_function_iff (w.classMap p) (w.classMap S) (w.classMap T)).mp jfn
  have preserves := (class_preservesSatisfaction_iff jfn).mp jTruth
  have target : (w.classMap T).val = relativeConstructibleStage X c := w.classMap_value T _ nextStage
  have source : (w.classMap S).val = relativeConstructibleStage X b := w.classMap_value S _ mapsStage
  have image : (w.classMap p).val = q := w.classMap_value p _ maps
  rw [image, source, target] at fn preserves
  exact ⟨bOrd.toOrdinal, cOrd.toOrdinal, w.ordinal_le_image _ _ ordinalImage, ordinalImage, nextOrdinal, fn, preserves⟩

private theorem Witness.image_restriction_total {height κ W X U graph α B g q : V}
    (w : Witness height κ W X U graph) (ordinal : IsOrdinal α) (known : RelativeConstructible X g)
    (old : Restricts X U (relativeConstructibleStage X α) B g) (maps : MapAt X U g q) :
    ∀ a ∈ relativeConstructibleStage X α, ∃! y, At E q a y := by
  obtain ⟨β, _, increases, _, _, function, _⟩ := w.image_restriction_on_stage ordinal known old maps
  intro a inside
  simpa only [at_iff_mem_kpair] using exists_unique_of_mem_function function a (stages_subset X increases a inside)

private theorem Witness.image_restriction_subset {height κ W X U graph A B g h p q : V}
    (w : Witness height κ W X U graph) {α β : Ordinal V} (before : α ≤ β)
    (knownG : RelativeConstructible X g) (knownH : RelativeConstructible X h)
    (first : Restricts X U (relativeConstructibleStage X (α : V)) A g)
    (second : Restricts X U (relativeConstructibleStage X (β : V)) B h)
    (atP : MapAt X U g p) (atQ : MapAt X U h q) : p ⊆ q := by
  letI := class_zf X
  let g' : ConstructiblePoint X := ⟨g, knownG⟩
  let h' : ConstructiblePoint X := ⟨h, knownH⟩
  have included : g ⊆ h := first.subset_of_domain second (stages_subset X before)
  have subset := (class_subset_iff (w.classMap g') (w.classMap h')).mp
    (w.classMap_subset ((class_subset_iff g' h').mpr included))
  rwa [w.classMap_value g' p atP, w.classMap_value h' q atQ] at subset

/-- On every domain covered by the available stages, the images of
their constructible restriction graphs define one set-sized map. -/
theorem Witness.iterated_restriction {height κ W X U graph D : V} (w : Witness height κ W X U graph)
    (bound : Ordinal V)
    (cover : ∀ a ∈ D, ∃ α ∈ (bound : V), a ∈ relativeConstructibleStage X α ∧
      ∃ B g, RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X α) B g) :
    ∃ B g : V, g ∈ B ^ D ∧ ∀ a ∈ D, ∀ y, At E g a y ↔ IteratedMapAt X U (bound : V) a y := by
  have total (a : V) (inside : a ∈ D) : ∃! y, IteratedMapAt X U (bound : V) a y := by
    obtain ⟨α, hα, atStage, B, g, known, original⟩ := cover a inside
    obtain ⟨q, ⟨_, maps⟩, _⟩ := w.class_image known
    have αOrd := IsOrdinal.of_mem hα
    obtain ⟨y, atY, _⟩ := w.image_restriction_total αOrd known original maps a atStage
    refine ⟨y, ⟨α, hα, atStage, B, g, q, known, original, maps, atY⟩, ?_⟩
    rintro z ⟨β, hβ, zStage, C, h, r, hKnown, another, image, atZ⟩
    let b := (IsOrdinal.of_mem hβ).toOrdinal
    let c := αOrd.toOrdinal
    rcases le_total c b with before | after
    · have hsub := w.image_restriction_subset before known hKnown original another maps image
      have there : At E r a y := (at_iff_mem_kpair r a y).mpr (hsub _ ((at_iff_mem_kpair q a y).mp atY))
      exact (w.image_restriction_total (IsOrdinal.of_mem hβ) hKnown another image a zStage).unique atZ there
    · have hsub := w.image_restriction_subset after hKnown known another original image maps
      have there : At E q a z := (at_iff_mem_kpair q a z).mpr (hsub _ ((at_iff_mem_kpair r a z).mp atZ))
      exact (w.image_restriction_total αOrd known original maps a atStage).unique there atY
  have defined := iteratedMapAt_definable X U (bound : V)
  obtain ⟨B, image⟩ := replacement_rel_exists_of_mem_existsUnique D (IteratedMapAt X U (bound : V)) total defined
  obtain ⟨g, function, reads⟩ := SetTheoryClosure.relation_graph_exists D B _
    defined total (fun a ha y hy => (image y).mpr ⟨a, ha, hy⟩)
  exact ⟨B, g, function, fun a ha y => (at_iff_mem_kpair g a y).trans (reads a ha y)⟩

/-- At a fixed bound, the next map takes the union of its covered
stages into itself. -/
theorem Witness.iterated_map_on_stage {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (bound : Ordinal V) (fixed : MapAt X U bound.val bound.val)
    (exhausts : ∀ a ∈ relativeConstructibleStage X bound.val,
      ∃ α < bound, a ∈ relativeConstructibleStage X α.val)
    (covered : ∀ α < bound, ∃ B g, RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X α.val) B g) :
    let D := relativeConstructibleStage X bound.val
    ∃ h ∈ D ^ D, ∀ a ∈ D, ∀ y, At E h a y ↔ IteratedMapAt X U bound.val a y := by
  let D := relativeConstructibleStage X bound.val
  obtain ⟨B, h, fn, entries⟩ := w.iterated_restriction bound (D := D) fun a ha => by
    obtain ⟨α, small, inside⟩ := exhausts a ha
    exact ⟨α.val, small, inside, covered α small⟩
  have inside (a y : V) (mapped : IteratedMapAt X U bound.val a y) : y ∈ D := by
    obtain ⟨α, small, inStage, C, g, q, known, old, atQ, edge⟩ := mapped
    have ordinal := IsOrdinal.of_mem small
    obtain ⟨β, γ, larger, atβ, atγ, qfn, _⟩ := w.image_restriction_on_stage ordinal known old atQ
    have βBelow : β < bound := (w.map_mem_iff (class_ordinal X ordinal.toOrdinal) (class_ordinal X bound) atβ fixed).mp small
    have γBelow : γ < bound := (w.map_mem_iff (class_ordinal X β) (class_ordinal X bound) atγ fixed).mp βBelow
    exact stages_subset X (le_of_lt γBelow) y
      (mem_of_mem_functions qfn ((at_iff_mem_kpair _ _ _).mp edge)).2
  have rangeBound : range h ⊆ D := by
    intro y hy
    obtain ⟨a, hit⟩ := mem_range_iff.mp hy
    have aIn := (mem_of_mem_functions fn hit).1
    exact inside a y ((entries a aIn y).mp ((at_iff_mem_kpair _ _ _).mpr hit))
  exact ⟨h, mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function fn) rangeBound, entries⟩

/-- The below-Θ restrictions supplied by the proper map suffice to
build the next map on the whole Θ-stage. -/
theorem Witness.iterated_below_theta {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∃ θ : ConstructiblePoint X, CarrierTheta (carrierPoint X) θ ∧
      let D := relativeConstructibleStage X θ.val
      ∃ h ∈ D ^ D, ∀ a ∈ D, ∀ y, At E h a y ↔ IteratedMapAt X U θ.val a y := by
  letI := class_zf X
  obtain ⟨θ, _, least, _, _, fixed, _, exhausts, covered⟩ := w.theta_and_restrictions closed
  letI : IsOrdinal θ.val := (class_ordinal_iff θ).mp least.1
  let bound := (inferInstance : IsOrdinal θ.val).toOrdinal
  refine ⟨θ, least, w.iterated_map_on_stage bound fixed ?_ covered⟩
  intro a inside
  obtain ⟨α, below, belongs⟩ := exhausts a inside
  exact ⟨(IsOrdinal.of_mem below).toOrdinal, below, belongs⟩

theorem Witness.iterated_fixes_carrier {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (bound : Ordinal V) (positive : ⊥ < bound)
    (covered : ∃ B g, RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X (∅ : V)) B g) :
    IteratedMapAt X U bound.val X X := by
  letI := class_zf X
  obtain ⟨B, g, known, restriction⟩ := covered
  have inside : X ∈ relativeConstructibleStage X (∅ : V) := by
    rw [stage_zero]
    exact TransitiveClosure.self_subset_transClosure X (by simp)
  let C := carrierPoint X
  let p : ConstructiblePoint X := ⟨g, known⟩
  have old := (class_at_iff p C C).mpr ((restriction.2 X inside X).mpr w.fixesCarrier)
  have mapped := (class_at_iff (w.classMap p) (w.classMap C) (w.classMap C)).mp (w.classMap_graph old)
  have fixed : (w.classMap C).val = X := w.classMap_value C X w.fixesCarrier
  rw [fixed] at mapped
  exact ⟨∅, positive, inside, B, g, _, known, restriction, w.classMap_at p, mapped⟩

/-- On the union of the covered stages below a fixed ordinal, the
next map preserves bounded formulas. -/
theorem Witness.iterated_preserves_bounded {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (bound : Ordinal V) (positive : ⊥ < bound) (fixed : MapAt X U bound.val bound.val)
    (exhausts : ∀ a ∈ relativeConstructibleStage X bound.val,
      ∃ α < bound, a ∈ relativeConstructibleStage X α.val)
    (covered : ∀ α < bound, ∃ B g, RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X α.val) B g)
    {n : Nat} {φ : SetTheorySemisentence n} (bounded : ℬ[∈, ℒₛₑₜ].Closure φ)
    (v values : Fin n → Stage X bound)
    (maps : ∀ i, IteratedMapAt X U bound.val (v i).val (values i).val) :
    φ.Evalb (includeStage X bound ∘ v) ↔ φ.Evalb (includeStage X bound ∘ values) := by
  have common {k : Nat} (args : Fin k → Stage X bound) :
      ∃ α < bound, ∀ i, (args i).val ∈ relativeConstructibleStage X α.val := by
    induction k with
    | zero => exact ⟨⊥, positive, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨α, hα, tail⟩ := ih (fun i => args i.succ)
      obtain ⟨β, hβ, head⟩ := exhausts (args 0).val (args 0).property
      refine ⟨max α β, max_lt_iff.mpr ⟨hα, hβ⟩, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact stages_subset X (le_max_right α β) _ head
      | succ i => exact stages_subset X (le_max_left α β) _ (tail i)
  obtain ⟨h, hfn, entries⟩ := w.iterated_map_on_stage bound fixed exhausts covered
  letI := IsFunction.of_mem hfn
  obtain ⟨α, small, source⟩ := common v
  obtain ⟨_, g, known, old⟩ := covered α small
  obtain ⟨q, ⟨_, atQ⟩, _⟩ := w.class_image known
  obtain ⟨β, γ, increases, _, _, fn, preserves⟩ := w.image_restriction_on_stage α.ordinal known old atQ
  let inputs (i : Fin n) : Stage X β := ⟨(v i).val, stages_subset X increases _ (source i)⟩
  have outputs (i : Fin n) : ∃ y ∈ relativeConstructibleStage X γ.val, (⟨(v i).val, y⟩ₖ : V) ∈ q :=
    exists_of_mem_function fn (v i).val (inputs i).property
  let targets (i : Fin n) : Stage X γ := ⟨Classical.choose (outputs i), (Classical.choose_spec (outputs i)).1⟩
  have edges (i : Fin n) : At E q (inputs i).val (targets i).val :=
    (at_iff_mem_kpair _ _ _).mpr (Classical.choose_spec (outputs i)).2
  have agrees (i : Fin n) : (targets i).val = (values i).val := by
    have step : IteratedMapAt X U bound.val (v i).val (targets i).val :=
      ⟨α.val, small, source i, _, g, q, known, old, atQ, edges i⟩
    let read := entries (v i).val (v i).property
    exact IsFunction.unique ((at_iff_mem_kpair _ _ _).mp ((read _).mpr step))
      ((at_iff_mem_kpair _ _ _).mp ((read _).mpr (maps i)))
  have first : includeStage X β ∘ inputs = includeStage X bound ∘ v :=
    funext fun _ => Subtype.ext rfl
  have last : includeStage X γ ∘ targets = includeStage X bound ∘ values :=
    funext fun i => Subtype.ext (agrees i)
  have transfer := (bounded_stage_truth β bounded inputs).symm.trans
    ((formula_eval_of_coded_map preserves (lower φ id Empty.elim) inputs targets edges).trans
      (bounded_stage_truth γ bounded targets))
  rwa [first, last] at transfer

end PalomarI0469.I0Witness
