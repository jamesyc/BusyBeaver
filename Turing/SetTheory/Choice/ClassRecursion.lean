module
public import Turing.SetTheory.Recursion.BoundedSelection
public import Turing.SetTheory.Order.WellOrdering

open Turing.Logic.Membership

/-! Set-length recursion with arbitrary total definable choices, using internal AC. -/
@[expose] public section

namespace Turing.SquareRepresentation.SquareContext.ClassUpdate

open Turing.Calculus.RelationEquations Turing.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A} {N : SquareContext M V} (U : ClassUpdate N)

/-- Internal Choice supplies the required well-orders from its internal AC. -/
theorem class_recursion_exists (choice : Turing.SetTheory.Membership.ChoiceFunctions N.mem) {w : V} (omega : Turing.SetTheory.Arithmetic.Omega N.mem w) (regular : N.Regular) :
    ∃ graph, Turing.SetTheory.Arithmetic.FunctionOn N.mem graph U.domain ∧
      ∀ i, N.mem i U.domain → ∃ prior value, Turing.SetTheory.Membership.Restricts N.mem graph i prior ∧
        Turing.SetTheory.Arithmetic.At N.mem graph i value ∧ U.choices U.key i prior value :=
  U.class_recursion_of_wellOrdering omega regular (fun _ stage _ => N.wellOrdering choice stage)

end Turing.SquareRepresentation.SquareContext.ClassUpdate
