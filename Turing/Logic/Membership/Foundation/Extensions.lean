module
public import Turing.Logic.Membership.Extensions
public import Turing.Logic.Membership.Foundation.Scoped

/-! Adjoin a sentence from either syntax backend to a theory in the other backend. -/
@[expose] public section
namespace Turing.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The scope certificate is retained while translating to the Foundation backend. -/
def adjoinFoundation (base : SetTheory) (p : Turing.Logic.Membership.Sentence) : SetTheory :=
  {q | Turing.Logic.AxiomSet.adjoin (· ∈ base) (toFoundation p) q}

/-- A Foundation sentence translates to a closed membership formula by construction. -/
def adjoinMembership (base : Turing.Logic.Membership.Theory) (p : SetTheorySentence) :
    Turing.Logic.Membership.Theory :=
  Turing.Logic.AxiomSet.adjoin base (fromFoundation p).formula

theorem models_adjoinFoundation_iff {V : Type u} [SetStructure V] [Nonempty V]
    (base : SetTheory) (p : Turing.Logic.Membership.Sentence) :
    V↓[ℒₛₑₜ] ⊧* adjoinFoundation base p ↔
      V↓[ℒₛₑₜ] ⊧* base ∧ ∀ env, eval (fun x y : V => x ∈ y) p.formula env := by
  change V↓[ℒₛₑₜ] ⊧* (base ∪ {toFoundation p}) ↔ _
  rw [Semantics.ModelsSet.union_iff, Semantics.ModelsSet.singleton_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h env
    exact (toFoundation_models p env).mp h
  · intro h
    obtain ⟨point⟩ := (inferInstance : Nonempty V)
    exact (toFoundation_models p (fun _ => point)).mpr (h _)

theorem models_adjoinMembership_iff {V : Type u} [SetStructure V] [Nonempty V]
    (base : Turing.Logic.Membership.Theory) (p : SetTheorySentence) :
    (adjoinMembership base p).AssignmentValid (fun x y : V => x ∈ y) ↔
      base.AssignmentValid (fun x y : V => x ∈ y) ∧ V↓[ℒₛₑₜ] ⊧ p := by
  exact Turing.Logic.Membership.Theory.assignmentValid_adjoin_iff_of_eval_iff base
    (fromFoundation p).formula (fun x y : V => x ∈ y) (inferInstance : Nonempty V)
    (fromFoundation_models p)

end Turing.Logic.Membership.Foundation
