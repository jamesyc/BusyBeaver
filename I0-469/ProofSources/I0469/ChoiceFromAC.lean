module
public import I0469.InternalChoice
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import I0451.Logic.SetAssignments

@[expose] public section
namespace PalomarI0469.InternalChoice
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.SetAssignments (atDef at_defines at_iff_mem_kpair)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem choice_iff_selectors : V↓[ℒₛₑₜ] ⊧ Axiom.choice ↔
    ∀ F : V, ((∀ A ∈ F, IsNonempty A) ∧
      (∀ A ∈ F, ∀ B ∈ F, (∃ p, p ∈ A ∧ p ∈ B) → A = B)) →
      ∃ C : V, ∀ A ∈ F, ∃! p, p ∈ C ∧ p ∈ A := by
  simp [Axiom.choice, models_iff, isNonempty, isNonempty_def, Rew.q_subst,
    Matrix.comp_vecCons', Function.comp_def]

private noncomputable def fiber (r x : V) : V := {p ∈ r ; ∃ y : V, p = ⟨x, y⟩ₖ}

private theorem mem_fiber (r x p : V) : p ∈ fiber r x ↔ p ∈ r ∧ ∃ y : V, p = ⟨x, y⟩ₖ := by
  simp [fiber]

private theorem fiber_definable (r : V) : ℒₛₑₜ-function₁[V] (fiber r) := by
  let spec (A x : V) := ∀ p : V, p ∈ A ↔ p ∈ r ∧ ∃ y : V, p = ⟨x, y⟩ₖ
  have definable : ℒₛₑₜ-relation spec := by unfold spec; definability
  exact definable.of_iff fun v => ⟨fun eq => eq.symm ▸ mem_fiber r (v 1),
    fun h => mem_ext_iff.mpr fun p => (h p).trans (mem_fiber r (v 1) p).symm⟩

/-- The model's choice axiom selects one ordered pair from each nonempty
fiber. The fiber sets are disjoint, even when their ranges overlap. -/
theorem choose_from_fibers (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) (r : V) :
    ∃ g, g ⊆ r ∧ ∀ x ∈ domain r, ∃! y, ⟨x, y⟩ₖ ∈ g := by
  classical
  have modelChoice := (choice_iff_selectors (V := V)).mp choice
  let F := repl (fiber r) (fiber_definable r) (domain r)
  have spec (A : V) : A ∈ F ↔ ∃ x ∈ domain r, A = fiber r x := repl_spec _
  have inhabited : ∀ A ∈ F, IsNonempty A := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := (spec A).mp hA
    obtain ⟨y, edge⟩ := mem_domain_iff.mp hx
    exact ⟨_, (mem_fiber r x _).mpr ⟨edge, y, rfl⟩⟩
  have disjoint : ∀ A ∈ F, ∀ B ∈ F, (∃ p, p ∈ A ∧ p ∈ B) → A = B := by
    rintro A hA B hB ⟨p, inA, inB⟩
    obtain ⟨x, _, rfl⟩ := (spec A).mp hA
    obtain ⟨u, _, rfl⟩ := (spec B).mp hB
    obtain ⟨_, y, pair⟩ := (mem_fiber r x p).mp inA
    obtain ⟨_, v, other⟩ := (mem_fiber r u p).mp inB
    exact congrArg (fiber r) (kpair_inj (pair.symm.trans other)).1
  obtain ⟨C, selected⟩ := modelChoice F ⟨inhabited, disjoint⟩
  let G := r ∩ C
  refine ⟨G, fun p hp => (mem_inter_iff.mp hp).1, fun x hx => ?_⟩
  have present : fiber r x ∈ F := (spec _).mpr ⟨x, hx, rfl⟩
  obtain ⟨p, ⟨inC, hasPair⟩, unique⟩ := selected (fiber r x) present
  obtain ⟨inR, y, rfl⟩ := (mem_fiber r x p).mp hasPair
  refine ⟨y, mem_inter_iff.mpr ⟨inR, inC⟩, fun z hz => ?_⟩
  obtain ⟨zR, zC⟩ := mem_inter_iff.mp hz
  exact (kpair_inj (unique _ ⟨zC, (mem_fiber r x _).mpr ⟨zR, z, rfl⟩⟩)).2

private def firstIndexDef : SetTheorySemisentence 5 :=
  “B i y height p. i ∈ height ∧ y ∈ B ∧ !atDef p i y ∧
    ∀ j ∈ i, ∀ z ∈ B, ¬!atDef p j z”

private theorem firstIndex_eval (B i y height p : V) :
    firstIndexDef.Evalb ![B, i, y, height, p] ↔ i ∈ height ∧ y ∈ B ∧ (⟨i, y⟩ₖ : V) ∈ p ∧
      ∀ j ∈ i, ∀ z ∈ B, (⟨j, z⟩ₖ : V) ∉ p := by
  simp [firstIndexDef, at_defines.iff, at_iff_mem_kpair, Matrix.vec_single_eq_const]

/-- If every nonempty set has an ordinal enumeration, selecting each
fiber's first occurrence gives the Foundation choice axiom. -/
theorem choice_of_ordinal_enumerations
    (enumerates : ∀ A : V, IsNonempty A → ∃ α : Ordinal V, ∃ p ∈ A ^ (α : V), range p = A) :
    V↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  apply (choice_iff_selectors (V := V)).mpr
  rintro F ⟨inhabited, disjoint⟩
  by_cases empty : F = ∅
  · exact ⟨∅, fun A hA => (not_mem_empty (empty ▸ hA)).elim⟩
  obtain ⟨A, hA⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
  obtain ⟨x, hx⟩ := (inhabited A hA).nonempty
  let Y := ⋃ˢ F
  obtain ⟨α, p, function, onto⟩ := enumerates Y ⟨x, mem_sUnion_iff.mpr ⟨A, hA, hx⟩⟩
  let height : V := α
  let first (B i y : V) := i ∈ (α : V) ∧ y ∈ B ∧ (⟨i, y⟩ₖ : V) ∈ p ∧
    ∀ j ∈ i, ∀ z ∈ B, (⟨j, z⟩ₖ : V) ∉ p
  have firstDef : ℒₛₑₜ-relation₃[V] first := by
    let args : Fin 5 → SetTheorySemiterm V 3 := ![#0, #1, #2, &height, &p]
    refine ⟨(Rew.embSubsts args) ▹ firstIndexDef, fun env => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have values : Semiterm.val env id ∘ args = ![env 0, env 1, env 2, height, p] := by
      simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
    simpa only [values, Semiformula.Evalb.eq_1] using firstIndex_eval (env 0) (env 1) (env 2) height p
  have withIndex : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => first (v 1) (v 0) (v 2)) :=
    firstDef.retraction ![1, 0, 2]
  have inFamily : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ F) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const F) (DefinableFunction.projection 0)
  let C := sep Y (fun y => ∃ B ∈ F, ∃ i, first B i y) (Definable.exs (inFamily.and (Definable.exs withIndex)))
  have read (y : V) : y ∈ C ↔ y ∈ Y ∧ ∃ B ∈ F, ∃ i, first B i y := by simp only [C, mem_sep_iff]
  refine ⟨C, fun B inF => ?_⟩
  let P (i : V) := i ∈ (α : V) ∧ ∃ z ∈ B, (⟨i, z⟩ₖ : V) ∈ p
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  obtain ⟨z, hz⟩ := (inhabited B inF).nonempty
  have hzY : z ∈ Y := mem_sUnion_iff.mpr ⟨B, inF, hz⟩
  obtain ⟨i, edge⟩ := mem_range_iff.mp (onto.symm ▸ hzY)
  have iIn := (mem_of_mem_functions function edge).1
  obtain ⟨a, ⟨aIn, y, hy, atY⟩, least⟩ := exists_minimal P defined
    ⟨(IsOrdinal.of_mem iIn).toOrdinal, iIn, z, hz, edge⟩
  have chosen : first B (a : V) y := ⟨aIn, hy, atY, fun j earlier t inB entry =>
    not_lt_of_ge (least (IsOrdinal.of_mem earlier).toOrdinal
      ⟨α.ordinal.toIsTransitive.transitive _ aIn j earlier, t, inB, entry⟩) earlier⟩
  refine ⟨y, ⟨(read y).mpr ⟨mem_sUnion_iff.mpr ⟨B, inF, hy⟩, B, inF, a, chosen⟩, hy⟩, ?_⟩
  rintro w ⟨inC, inB⟩
  obtain ⟨_, D, inD, j, jIn, wIn, atW, noEarlier⟩ := (read w).mp inC
  have same : D = B := disjoint D inD B inF ⟨w, wIn, inB⟩
  subst D
  let b := (IsOrdinal.of_mem jIn).toOrdinal
  have later : a ≤ b := least b ⟨jIn, w, inB, atW⟩
  have earlier : b ≤ a := le_of_not_gt fun low => noEarlier a low y hy atY
  have eq : (a : V) = j := congrArg Ordinal.val (le_antisymm later earlier)
  exact (exists_unique_of_mem_function function j jIn).unique atW (eq ▸ atY)

theorem closed_of_choice (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) :
    ClosedChoice.ClosedChoiceOn (fun (r x y : V) => ⟨x, y⟩ₖ ∈ r) := by
  intro r a
  obtain ⟨g, included, choose⟩ := choose_from_fibers choice r
  let D := insert a (domain r ∪ range r)
  refine ⟨g, D, ⟨by simp [D], included⟩, ?_⟩
  rintro x _ ⟨z, edge⟩
  obtain ⟨y, selected, unique⟩ := choose x (mem_domain_of_kpair_mem edge)
  exact ⟨y, by simp [D, mem_range_of_kpair_mem (included _ selected)], selected, unique⟩

theorem zfc_proves_pointed : (𝗭𝗙𝗖 : SetTheory) ⊢ pointedSentence := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  letI : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := (𝗭𝗙𝗖 : SetTheory)) inferInstance
  have choice := Theory.models M (𝗭𝗙𝗖 : SetTheory) (show Axiom.choice ∈ (𝗭𝗙𝗖 : SetTheory) from Or.inr rfl)
  exact models_iff_pointed.mpr (pointed_of_closed (closed_of_choice choice))

end PalomarI0469.InternalChoice
