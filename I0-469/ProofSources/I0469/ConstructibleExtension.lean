module
public import I0469.ConstructibleSatisfactionAbsoluteness
public import I0469.ConstructibleReplacement
public import I0469.RelativeClassStages
public import I0469.I0PowerRestriction
public import I0469.ClassRankAbsoluteness
public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import I0469.RankConstruction

public section
namespace PalomarI0469.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible cumulativeLevel relativeConstructibleStage)
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (CodedElementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A transitive set of parameters for adjoining one set to the relative
constructible class. Both named parameters belong to the initial stage. -/
@[expose] noncomputable def extensionBase (X parameter : V) : V :=
  TransitiveClosure.transClosure ({X, parameter} : V)

abbrev ExtendedPoint (X parameter : V) := ConstructiblePoint (extensionBase X parameter)

theorem class_extend_mem {X parameter a : V} (present : a ∈ ({X, parameter} : V)) :
    RelativeConstructible (extensionBase X parameter) a :=
  class_mem (base_in_class _) (TransitiveClosure.self_subset_transClosure a present)

theorem extension_has_base (X parameter : V) : RelativeConstructible (extensionBase X parameter) X :=
  class_extend_mem (by simp)

theorem extension_has_parameter (X parameter : V) : RelativeConstructible (extensionBase X parameter) parameter :=
  class_extend_mem (by simp)

/-- Adjoining a set to the constructible base preserves the original
relative constructible class when the base is transitive. -/
theorem extension_contains_class {X : V} (transitive : IsTransitive X) (parameter : V)
    {x : V} (constructed : RelativeConstructible X x) :
    RelativeConstructible (extensionBase X parameter) x := by
  let base := extensionBase X parameter
  letI := class_zf base
  let Xpoint : ExtendedPoint X parameter := ⟨X, extension_has_base X parameter⟩
  exact TransitiveClass.class_contains_constructible Xpoint transitive (class_ordinal base)
    (definableSubsets_val (P := RelativeConstructible base)) constructed

/-- The extension has the same cumulative ranks through its carrier. -/
theorem extension_rank_val {X : V} (γ : Ordinal V) (carrier : X = cumulativeLevel (γ : V))
    (parameter : V) (β : Ordinal V) (fits : β ≤ γ) :
    letI := class_zf (extensionBase X parameter)
    (cumulativeLevel (⟨β, class_ordinal (extensionBase X parameter) β⟩ : ExtendedPoint X parameter)).val =
      cumulativeLevel (β : V) := by
  letI := class_zf (extensionBase X parameter)
  exact TransitiveClass.cumulativeLevel_val γ (carrier ▸ extension_has_base X parameter)
    (class_ordinal (extensionBase X parameter)) β fits

/-- Agreement one rank above the carrier is equivalent to agreement on
the constructible subsets of the carrier. -/
theorem extension_power_agreement (X parameter : V) :
    letI := class_zf X
    letI := class_zf (extensionBase X parameter)
    (℘ (carrierPoint X)).val = (℘ (⟨X, extension_has_base X parameter⟩ : ExtendedPoint X parameter)).val ↔
      ∀ A ⊆ X, RelativeConstructible X A ↔ RelativeConstructible (extensionBase X parameter) A := by
  letI := class_zf X
  letI := class_zf (extensionBase X parameter)
  let old := carrierPoint X
  let new : ExtendedPoint X parameter := ⟨X, extension_has_base X parameter⟩
  constructor
  · intro same A included
    exact ((TransitiveClass.mem_class_power old A).trans (and_iff_right included)).symm.trans
      ((Iff.of_eq (congrArg (fun S : V => A ∈ S) same)).trans
        ((TransitiveClass.mem_class_power new A).trans (and_iff_right included)))
  · intro agree
    apply mem_ext_iff.mpr
    intro A
    rw [TransitiveClass.mem_class_power, TransitiveClass.mem_class_power]
    exact and_congr_right fun included => agree A included

/-- Agreement on subsets of the carrier and availability of the
restriction graph suffice to realize the rank axiom in the extension. -/
theorem extension_models_rank {X : V} (γ : Ordinal V) (carrier : X = cumulativeLevel (γ.succ : V))
    (parameter : V) (agreement : ∀ A ⊆ X,
      RelativeConstructible X A ↔ RelativeConstructible (extensionBase X parameter) A)
    {g : V} (present : RelativeConstructible (extensionBase X parameter) g)
    (coded : letI := class_zf X; CodedElementary (℘ (carrierPoint X)).val g)
    (moves : ∃ x ∈ X, ¬At (fun a b : V => a ∈ b) g x x) :
    letI := class_zf (extensionBase X parameter)
    (ExtendedPoint X parameter)↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence := by
  letI := class_zf X
  let base := extensionBase X parameter
  letI := class_zf base
  let C : ExtendedPoint X parameter := ⟨X, extension_has_base X parameter⟩
  let index : ExtendedPoint X parameter := ⟨γ, class_ordinal base γ⟩
  let δ := ((class_ordinal_iff index).mpr γ.ordinal).toOrdinal
  let graph : ExtendedPoint X parameter := ⟨g, present⟩
  have idx : (δ.succ.val).val = (γ.succ : V) := by
    simp only [Ordinal.succ_val, TransitiveClass.succ_val, δ, index] <;> rfl
  have rank : (cumulativeLevel δ.succ.val).val = X := by
    let top : ExtendedPoint X parameter := ⟨γ.succ, class_ordinal base γ.succ⟩
    have equal : δ.succ.val = top := Subtype.ext idx
    rw [equal]
    exact (extension_rank_val γ.succ carrier parameter γ.succ le_rfl).trans carrier.symm
  have level : cumulativeLevel δ.succ.val = C := Subtype.ext rank
  have power : (℘ (carrierPoint X)).val = (℘ C).val :=
    (extension_power_agreement X parameter).mpr agreement
  have old : CodedElementary (℘ (carrierPoint X)).val g := coded
  have inner : CodedElementary (℘ C) graph := class_codedElementary_of_ambient (power ▸ old)
  obtain ⟨x, inside, moved⟩ := moves
  let critical : ExtendedPoint X parameter := ⟨x, class_mem C.property inside⟩
  have transitive : IsTransitive C := by
    apply (TransitiveClass.transitive_iff C).mpr
    change IsTransitive X
    rw [carrier]
    exact RankStage.level_transitive γ.succ
  have found : critical ∈ ℘ C := mem_power_iff.mpr (transitive.transitive critical inside)
  have changes : ¬At (fun a b : ExtendedPoint X parameter => a ∈ b) graph critical critical :=
    fun h => moved ((class_at_iff graph critical critical).mp h)
  refine RankStatement.models_iff_embedding.mpr ⟨δ, graph, ?_⟩
  rw [RankStage.level_succ δ.succ, level]
  exact ⟨inner, critical, found, changes⟩

/-- Adjoining the actual restriction graph realizes the rank axiom
whenever adjoining it preserves the constructible subsets of the carrier. -/
theorem rank_in_extension_of_no_new_subsets {height κ lower X U graph : V}
    (w : I0Witness.Witness height κ lower X U graph) :
    letI := class_zf X
    ∃ h, h ⊆ (℘ (carrierPoint X)).val ×ˢ (℘ (carrierPoint X)).val ∧
      (∀ x ∈ (℘ (carrierPoint X)).val, ∀ y, At (fun a b : V => a ∈ b) h x y ↔ I0Witness.MapAt X U x y) ∧
      ((∀ A ⊆ X, RelativeConstructible (extensionBase X h) A → RelativeConstructible X A) →
        letI := class_zf (extensionBase X h)
        (ExtendedPoint X h)↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) := by
  letI := class_zf X
  obtain ⟨h, bounds, coded, edges, moves⟩ := w.restricts_class_power
  have transitive : IsTransitive X := w.carrier.symm ▸
    RankStage.level_transitive w.heightOrdinal.toOrdinal.succ
  refine ⟨h, bounds, edges, fun noNew => ?_⟩
  exact extension_models_rank w.heightOrdinal.toOrdinal w.carrier h
    (fun A included => ⟨extension_contains_class transitive h, noNew A included⟩)
    (extension_has_parameter X h) coded moves

/-- At a successor height the carrier itself has double-successor
rank. Only a successor-closed height requires passing to an extension. -/
theorem rank_or_limit_height {height κ lower X U graph : V} (w : I0Witness.Witness height κ lower X U graph) :
    (V↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) ∨
      RankStatement.SuccClosed w.heightOrdinal.toOrdinal := by
  rcases RankStatement.succ_or_closed w.heightOrdinal.toOrdinal with ⟨β, shape⟩ | closed
  · obtain ⟨j, coded, inside, moves⟩ := w.restricts_carrier
    have exactRank : X = cumulativeLevel (β.succ.succ : V) :=
      w.carrier.trans (congrArg (fun a : V => cumulativeLevel (SetTheory.succ a)) (congrArg Ordinal.val shape))
    refine .inl (RankStatement.models_iff_embedding.mpr ⟨β, j, ?_⟩)
    rw [← exactRank]
    exact ⟨coded, κ, inside, moves⟩
  · exact .inr closed

end PalomarI0469.RelativeHierarchy
