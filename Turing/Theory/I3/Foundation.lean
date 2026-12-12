module
public import Turing.Theory.I3.Model
public import Turing.Logic.Membership.Foundation.Extensions

/-! The I₃ sentence over an arbitrary Foundation set theory. -/
@[expose] public section
namespace Turing.Theory.I3.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def withI3 (base : SetTheory) : SetTheory :=
  Turing.Logic.Membership.Foundation.adjoinFoundation base ⟨i3Axiom, i3_closed⟩

theorem models_withI3_iff {V : Type u} [SetStructure V] [Nonempty V] (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* withI3 base ↔ V↓[ℒₛₑₜ] ⊧* base ∧
      Turing.Logic.FirstOrder.Internal.HasI3 (fun x y : V => x ∈ y) := by
  rw [withI3, Turing.Logic.Membership.Foundation.models_adjoinFoundation_iff]
  exact and_congr Iff.rfl
    (Turing.Logic.Membership.Theory.valid_iff_of_eval_iff (inferInstance : Nonempty V)
      (fun _ => Turing.Logic.Membership.UncheckedSetFormula.holds_i3))

end Turing.Theory.I3.Foundation
