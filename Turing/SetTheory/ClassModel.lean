module
public import Turing.Calculus.RelationEquations.ClassAlgebra

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Logic.FirstOrder.Expanded

open Turing.SquareRepresentation Turing.SetTheory.Membership

variable {V : Type}

/-- Read represented relations using explicit membership operations and the
schemas admitted by the expanded language. No named theory or Choice is assumed. -/
noncomputable def squareContext {E G : V → V → Prop} (operations : Operations E)
    (schemas : Schemas E (Binary E G)) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E G) V := by
  let p := Classical.choice inhabited
  have included : ∀ r, BinaryFormula (ClassRelation.square E G) r → Binary E G r := by
    rintro r ⟨params, phi, scope, meaning⟩
    exact (ClassRelation.binary_class phi params p scope).congr meaning
  exact SquareContext.ofOperations (ClassRelation.square E G) inhabited operations
    (fun _ _ => Iff.rfl) (schemas.restrict included included)

end Turing.Logic.FirstOrder.Expanded
