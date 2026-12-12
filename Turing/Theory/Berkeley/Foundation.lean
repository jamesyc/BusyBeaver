module
public import Turing.Theory.Berkeley.AxiomSemantics
public import Turing.Logic.Membership.Foundation.Extensions

/-! The Berkeley sentence over an arbitrary Foundation set theory. -/
@[expose] public section
namespace Turing.Theory.Berkeley.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def withBerkeley (base : SetTheory) : SetTheory :=
  Turing.Logic.Membership.Foundation.adjoinFoundation base ⟨berkeleyAxiom, berkeleyAxiom_closed⟩

theorem models_withBerkeley_iff {V : Type u} [SetStructure V] [Nonempty V] (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* withBerkeley base ↔ V↓[ℒₛₑₜ] ⊧* base ∧
      ∃ omega delta, IsBerkeley (fun x y : V => x ∈ y) omega delta := by
  rw [withBerkeley, Turing.Logic.Membership.Foundation.models_adjoinFoundation_iff]
  exact and_congr Iff.rfl
    (Turing.Logic.Membership.Theory.valid_iff_of_eval_iff (inferInstance : Nonempty V)
      (fun _ => eval_berkeleyAxiom))

end Turing.Theory.Berkeley.Foundation
