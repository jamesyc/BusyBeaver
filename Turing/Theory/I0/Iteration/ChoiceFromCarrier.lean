module
public import Turing.SetTheory.Choice.CodedChoiceFromAC
public import Turing.SetTheory.Choice.CodedOrdinalCover

public section
namespace Turing.Theory.I0.Iteration.InternalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open CollapseRecursion (ordinal_product_enumeration)
open Turing.SetTheory.Graphs.DefinableClosure (product_surjection compose_onto)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If the carrier has an ordinal enumeration and every set is covered
by the carrier times some ordinal, the model satisfies ordinary Choice. -/
theorem choice_of_carrier_enumeration {X : V} (α : Ordinal V) {f : V} (function : f ∈ X ^ (α : V))
    (onto : range f = X)
    (covers : ∀ A : V, IsNonempty A → ∃ β : Ordinal V, ∃ q ∈ A ^ (X ×ˢ (β : V)), range q = A) :
    V↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  apply choice_of_ordinal_enumerations
  intro A inhabited
  obtain ⟨β, q, valid, cover⟩ := covers A inhabited
  obtain ⟨γ, s, enumerates, exactS⟩ := ordinal_product_enumeration α β
  obtain ⟨p, product, exactP⟩ := product_surjection function onto (β : V)
  have composed := compose_function enumerates product
  exact ⟨γ, compose (compose s p) q, compose_function composed valid,
    compose_onto valid (compose_onto product exactS exactP) cover⟩

end Turing.Theory.I0.Iteration.InternalChoice
