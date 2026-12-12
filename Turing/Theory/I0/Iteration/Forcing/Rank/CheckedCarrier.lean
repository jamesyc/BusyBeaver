module
public import Turing.Theory.I0.Iteration.Forcing.Rank.DiagonalAgreement

public section


open Turing.OmegaInterpretation

open Turing.SetTheory.Choice (subset_retraction)

open Turing.SetTheory
open Turing.SetTheory.Graphs

open Turing.SetTheory.Classes (class_zf)

namespace Turing.SetTheory.Forcing
open Turing.Theory.I0.Iteration
open Turing.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank (cumulativeLevel)
open Turing.SetTheory.Graphs Turing.SetTheory.RelativeHierarchy Turing.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In any generic extension of the normalized outer ground, choice
on the new rank carrier gives choice for all sets. Every ground carrier
member remains a subset of the new lower rank. -/
theorem DiagonalGround.generic_choice_of_carrier {Y k : V} (d : DiagonalGround Y k) :
    letI := class_zf (extensionBase Y k)
    let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
    ∀ (height : Ordinal (ExtendedPoint Y k)), C = cumulativeLevel height.succ.val →
      ∀ {P o one : ExtendedPoint Y k} (laws : Iteration.OrderLaws P o one) (G : GroundGeneric P (Refines o)),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        ∀ γ : Ordinal (GenericExtension laws.2.1 G laws.1),
          HistoryChoiceOn γ.val (℘ (cumulativeLevel (j.toEmbedding height.val))) → HistoryChoice γ.val := by
  letI := class_zf (extensionBase Y k)
  let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
  have chart := extension_carrier_presentation d.transitive (ForwardConsistency.graph_members_constructible d.graph) d.presentation
  dsimp only
  intro height rank P o one laws G
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  intro γ dc
  have old : j.toEmbedding C ⊆ ℘ (cumulativeLevel (j.toEmbedding height.val)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff z C).mp hz
    have inside : x ∈ ℘ (cumulativeLevel height.val) := (rank.trans (Turing.SetTheory.Rank.level_succ height)) ▸ hx
    exact mem_power_iff.mpr (subset_trans (j.map_subset (mem_power_iff.mp inside)) (RankForcing.map_level_subset j height))
  obtain ⟨p,hp⟩ := chart.populated.nonempty
  have pop : IsNonempty (j.toEmbedding C) := ⟨_,(j.mem_iff _ _).mpr hp⟩
  obtain ⟨r,fn,onto⟩ := subset_retraction old pop
  exact history_choice_of_ordinal_covers γ pop (dc.of_surjection fn onto)
    (generic_carrier_covers laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 chart.covers)

end Turing.SetTheory.Forcing
