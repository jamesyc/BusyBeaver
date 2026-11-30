module
public import I0469.I0Theory
public import I0469.RankLevels
public import I0469.CodedSatisfactionOn

@[expose] public section
namespace PalomarI0469.I0Witness
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0Theory
open I0451.Logic (evenOrdinalDef constructibleUltrafilterDef)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_defines relativeConstructible_defines RelativeConstructible
  relativeConstructibleStage relativeConstructibleStage_defines domainMem mem_ofNat_iff)
open I0451.Logic.SetAssignments (at_defines at_iff_mem_kpair PreservesSatisfaction preservesSatisfaction_defines)
open I0451.AssignmentCode I0451.Logic.SetFormulaPrograms
open I0451.Logic.SetAssignments (ReadsTuple)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

def MapAt (X U x y : V) : Prop := ultrapowerEmbeddingDef.Evalb ![X, U, x, y]

set_option maxRecDepth 2048 in
theorem map_at_definable (X U : V) : ℒₛₑₜ-relation[V] (MapAt X U) := by
  let args : Fin 4 → SetTheorySemiterm V 2 := ![&X, &U, #0, #1]
  refine ⟨(Rew.embSubsts args) ▹ ultrapowerEmbeddingDef, fun e => ?_⟩
  change ((Rew.embSubsts args) ▹ ultrapowerEmbeddingDef).Eval e id ↔ MapAt X U (e 0) (e 1)
  rw [Semiformula.eval_embSubsts]
  have read : Semiterm.val e id ∘ args = ![X, U, e 0, e 1] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  simpa only [read, MapAt]

def Restricts (X U domain target graph : V) : Prop :=
  graph ∈ target ^ domain ∧ ∀ x ∈ domain, ∀ y, I0451.AssignmentCode.At E graph x y ↔ MapAt X U x y

theorem restriction_eval (X U domain target graph : V) :
    ultrapowerRestrictionDef.Evalb ![X, U, domain, target, graph] ↔ Restricts X U domain target graph := by
  simp [ultrapowerRestrictionDef, Restricts, MapAt, functionGraph_defines.iff, at_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem Restricts.map_iff {X U domain target graph x y : V} (h : Restricts X U domain target graph)
    (inside : x ∈ domain) : MapAt X U x y ↔ ⟨x, y⟩ₖ ∈ graph :=
  (h.2 x inside y).symm.trans (at_iff_mem_kpair graph x y)

theorem Restricts.map_unique {X U domain target graph x : V} (h : Restricts X U domain target graph)
    (inside : x ∈ domain) : ∃! y, MapAt X U x y := by
  simpa only [h.map_iff inside] using exists_unique_of_mem_function h.1 x inside

theorem Restricts.subset_of_domain {X U d e a b g h : V}
    (first : Restricts X U d a g) (second : Restricts X U e b h) (included : d ⊆ e) : g ⊆ h := by
  intro edge inside
  obtain ⟨x, hx, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function first.1 edge inside)
  exact (second.map_iff (included x hx)).mp ((first.map_iff hx).mpr inside)

/-- Each internal constructible stage has a set-sized graph of the same
ultrapower map. Satisfaction includes internally finite formula words. -/
theorem stage_graphs (X U : V) : elementaryOnConstructibleStagesDef.Evalb ![X, U] ↔
    ∀ a, IsOrdinal a → ∃ b g : V, IsOrdinal b ∧ MapAt X U a b ∧
      MapAt X U (relativeConstructibleStage X a) (relativeConstructibleStage X b) ∧
      Restricts X U (relativeConstructibleStage X a) (relativeConstructibleStage X b) g ∧
      PreservesSatisfaction (relativeConstructibleStage X a) (relativeConstructibleStage X b) g := by
  have restriction (d e g : V) : ultrapowerRestrictionDef.Eval (X :> U :> d :> e :> fun _ : Fin 1 => g) Empty.elim ↔
      Restricts X U d e g := by
    simpa only [Matrix.vec_single_eq_const] using restriction_eval X U d e g
  have read : elementaryOnConstructibleStagesDef.Evalb ![X, U] ↔
      ∀ a, IsOrdinal a → ∃ b d e g : V, IsOrdinal b ∧ MapAt X U a b ∧
        d = relativeConstructibleStage X a ∧ e = relativeConstructibleStage X b ∧ MapAt X U d e ∧
        Restricts X U d e g ∧ PreservesSatisfaction d e g := by
    simp [elementaryOnConstructibleStagesDef, MapAt, restriction, IsOrdinal.defined.iff,
      relativeConstructibleStage_defines.iff, preservesSatisfaction_defines.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [read]
  constructor
  · intro h a ordinal
    obtain ⟨b, d, e, g, bo, mapped, rfl, rfl, stages, restricts, preserves⟩ := h a ordinal
    exact ⟨b, g, bo, mapped, stages, restricts, preserves⟩
  · intro h a ordinal
    obtain ⟨b, g, bo, mapped, stages, restricts, preserves⟩ := h a ordinal
    exact ⟨b, _, _, g, bo, mapped, rfl, rfl, stages, restricts, preserves⟩

structure Witness (height κ lower X U graph : V) : Prop where
  even : evenOrdinalDef.Evalb ![height]
  criticalOrdinal : IsOrdinal κ
  below : κ ∈ height
  lowerLevel : lower = cumulativeLevel height
  carrier : X = cumulativeLevel (SetTheory.succ height)
  ultrafilter : constructibleUltrafilterDef.Evalb ![X, U]
  collapse : realizesUltrapowerDef.Evalb ![X, U]
  fixesCarrier : MapAt X U X X
  fixesHeight : MapAt X U height height
  movesCritical : ¬ MapAt X U κ κ
  fixesBelow : ∀ i ∈ κ, MapAt X U i i
  restriction : Restricts X U lower lower graph
  proper : RelativeConstructible X graph
  stages : elementaryOnConstructibleStagesDef.Evalb ![X, U]

theorem models_iff_witness : V↓[ℒₛₑₜ] ⊧ i0SetAxiom ↔ ∃ height κ lower X U graph : V, Witness height κ lower X U graph := by
  have reading (X U D graph : V) : ultrapowerRestrictionDef.Eval (X :> U :> D :> D :> fun _ : Fin 1 => graph) Empty.elim ↔
      Restricts X U D D graph := by
    simpa only [Matrix.vec_single_eq_const] using restriction_eval X U D D graph
  have unfolded : V↓[ℒₛₑₜ] ⊧ i0SetAxiom ↔ ∃ height κ lower X U graph : V,
      evenOrdinalDef.Evalb ![height] ∧ IsOrdinal κ ∧ κ ∈ height ∧ lower = cumulativeLevel height ∧
      X = cumulativeLevel (SetTheory.succ height) ∧ constructibleUltrafilterDef.Evalb ![X, U] ∧
      realizesUltrapowerDef.Evalb ![X, U] ∧ MapAt X U X X ∧ MapAt X U height height ∧ ¬MapAt X U κ κ ∧
      (∀ i ∈ κ, MapAt X U i i) ∧ Restricts X U lower lower graph ∧ RelativeConstructible X graph ∧
      elementaryOnConstructibleStagesDef.Evalb ![X, U] := by
    simp [i0SetAxiom, models_iff, reading, MapAt, IsOrdinal.defined.iff, cumulativeLevel_defines.iff,
      succ.defined.iff, relativeConstructible_defines.iff, Matrix.comp_vecCons', Function.comp_def,
      Matrix.vec_single_eq_const]
  simp only [unfolded]
  constructor
  · rintro ⟨height, κ, D, X, U, g, a, b, c, d, e, f, p, q, r, s, t, u, v, w⟩
    exact ⟨height, κ, D, X, U, g, a, b, c, d, e, f, p, q, r, s, t, u, v, w⟩
  · rintro ⟨height, κ, D, X, U, g, a, b, c, d, e, f, p, q, r, s, t, u, v, w⟩
    exact ⟨height, κ, D, X, U, g, a, b, c, d, e, f, p, q, r, s, t, u, v, w⟩

theorem Witness.heightOrdinal {height κ lower X U graph : V} (w : Witness height κ lower X U graph) : IsOrdinal height := by
  have info := w.even
  simp only [evenOrdinalDef, LogicalConnective.HomClass.map_and] at info
  simpa [Semiformula.eval_nestFormulae, IsOrdinal.defined.iff, Matrix.vecForall_iff,
    Matrix.vec_single_eq_const, Function.comp_def] using info.1

theorem Witness.moves_lower {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    κ ∈ lower ∧ ⟨κ, κ⟩ₖ ∉ graph := by
  have inside : κ ∈ lower := w.lowerLevel.symm ▸ RankStage.ordinal_subset_level w.heightOrdinal.toOrdinal κ w.below
  exact ⟨inside, fun loop => w.movesCritical ((w.restriction.map_iff inside).mpr loop)⟩

attribute [local irreducible] MapAt

/-- The stage graphs agree on the constructible class because all of
them restrict the very same ultrapower relation. -/
theorem Witness.class_image {height κ lower X U graph x : V} (w : Witness height κ lower X U graph)
    (inClass : RelativeConstructible X x) : ∃! y, RelativeConstructible X y ∧ MapAt X U x y := by
  obtain ⟨a, ordinal, inside⟩ := inClass
  obtain ⟨b, g, bOrdinal, _, _, restriction, _⟩ := (stage_graphs X U).mp w.stages a ordinal
  obtain ⟨y, inTarget, graphValue⟩ := exists_of_mem_function restriction.1 x inside
  have value : MapAt X U x y := (restriction.map_iff inside).mpr graphValue
  exact ⟨y, ⟨⟨b, bOrdinal, inTarget⟩, value⟩,
    fun z hz => (exists_unique_of_mem_function restriction.1 x inside).unique
      ((restriction.map_iff inside).mp hz.2) graphValue⟩

theorem Witness.critical_image {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∃ y ∈ lower, y ≠ κ ∧ MapAt X U κ y := by
  obtain ⟨inside, _⟩ := w.moves_lower
  obtain ⟨y, inLower, value⟩ := exists_of_mem_function w.restriction.1 κ inside
  have image : MapAt X U κ y := (w.restriction.map_iff inside).mpr value
  refine ⟨y, inLower, ?_, image⟩
  rintro rfl
  exact w.movesCritical image

/-- A stage restriction agrees with the ultrapower map and preserves
ordinary formulas between its two possibly different stage domains. -/
theorem Restricts.elementary {X U d e g : V} (restriction : Restricts X U d e g)
    (preserves : PreservesSatisfaction d e g) :
    ∃ f : Domain E d → Domain E e, (∀ x, MapAt X U x.val (f x).val) ∧
      ∀ {n : Nat} (φ : I0451.Identity.Formula n) (v : Fin n → Domain E d),
        φ.eval (domainMem d) v ↔ φ.eval (domainMem e) (f ∘ v) := by
  have output (x : Domain E d) := exists_of_mem_function restriction.1 x.val x.property
  let f (x : Domain E d) : Domain E e := ⟨Classical.choose (output x), (Classical.choose_spec (output x)).1⟩
  have entries (x : Domain E d) : At E g x.val (f x).val :=
    (at_iff_mem_kpair g _ _).mpr (Classical.choose_spec (output x)).2
  exact ⟨f, fun x => (restriction.2 x.val x.property _).mp (entries x),
    fun φ v => formula_eval_of_coded_map preserves φ v (f ∘ v) (fun i => entries (v i))⟩

end PalomarI0469.I0Witness
