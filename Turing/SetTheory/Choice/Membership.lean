module
public import Turing.SetTheory.Choice.PointedSentence
public import Turing.Logic.Membership.Extensions
public import Turing.Logic.Membership.Foundation.Extensions

/-! Pointed dependent choice in the membership calculus, over an arbitrary base. -/
@[expose] public section
namespace Turing.SetTheory.Choice.Membership

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.Membership
open Turing.Logic.Membership.Foundation (fromFoundation fromFoundation_models)

/-- The same choice sentence, translated to membership syntax. -/
def pointedDCAxiom : Turing.Logic.Membership.Formula :=
  (fromFoundation pointedSentence).formula

theorem pointedDCAxiom_closed : Closed pointedDCAxiom :=
  (fromFoundation pointedSentence).bound

def withPointedDC (base : Turing.Logic.Membership.Theory) : Turing.Logic.Membership.Theory :=
  Turing.Logic.AxiomSet.adjoin base pointedDCAxiom

theorem pointedDCAxiom_eval {V : Type u} [SetStructure V] [Nonempty V] (env : Nat → V) :
    Turing.Logic.Membership.eval (fun x y : V => x ∈ y) pointedDCAxiom env ↔
      V↓[ℒₛₑₜ] ⊧ pointedSentence :=
  fromFoundation_models pointedSentence env

/-- Zermelo set theory supplies the internal function and natural-number operations
used in the semantic formulation of pointed dependent choice. -/
theorem models_withPointedDC_iff_of_foundationZ {V : Type u}
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (base : Turing.Logic.Membership.Theory) :
    (withPointedDC base).AssignmentValid (fun x y : V => x ∈ y) ↔
      base.AssignmentValid (fun x y : V => x ∈ y) ∧ PointedDC V := by
  rw [withPointedDC, Turing.Logic.Membership.Theory.assignmentValid_adjoin_iff]
  exact and_congr Iff.rfl
    (Turing.Logic.Membership.Theory.valid_iff_of_eval_iff (inferInstance : Nonempty V)
      (fun env => (pointedDCAxiom_eval env).trans models_iff_pointed))

end Turing.SetTheory.Choice.Membership
