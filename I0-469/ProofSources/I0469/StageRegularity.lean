module
public import I0469.SourceBase
public import I0469.RankStage

@[expose] public section
namespace PalomarI0469.RankStage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

/-- If every stage in a nonempty subfamily had an earlier stage in the
subfamily, the intersection would belong to itself. -/
theorem regularity_of_stages (model : SourceBase.BareModel V) {L : V}
    (stages : ∀ a ∈ L, Equation L a) (A : V) (subset : A ⊆ L) (present : ∃ a : V, a ∈ A) :
    ∃ a ∈ A, ∀ b ∈ A, b ∉ a := by
  classical
  obtain ⟨a₀, h₀⟩ := present
  obtain ⟨I, intersection⟩ := model.separate a₀ (fun x : V => ∀ a ∈ A, x ∈ a) (by definability)
  by_contra none
  have every : ∀ a ∈ A, I ∈ a := by
    intro a ha
    have earlier : ∃ b ∈ A, b ∈ a := by
      by_contra noEarlier
      exact none ⟨a, ha, fun b hb edge => noEarlier ⟨b, hb, edge⟩⟩
    obtain ⟨b, hb, edge⟩ := earlier
    exact (stages a (subset a ha) I).mpr ⟨b, subset b hb, edge, fun x hx => ((intersection x).mp hx).2 b hb⟩
  exact model.irrefl I ((intersection I).mpr ⟨every a₀ h₀, every⟩)

end PalomarI0469.RankStage
