module
public import Turing.SetTheory.Recursion.BoundedSelection
public import Turing.SetTheory.Order.WellOrdering

/-! Set-length recursion with arbitrary total definable choices, using internal AC. -/
@[expose] public section

namespace Turing.SquareRepresentation.SquareContext.ClassUpdate

open Turing.Equations Turing.Logic.FirstOrder

variable {A V : Type} {M : Algebra A} {N : SquareContext M V} (U : ClassUpdate N)

/-- Internal Choice supplies the required well-orders from its internal AC. -/
theorem class_recursion_exists (choice : Turing.SetTheory.Membership.ChoiceFunctions N.mem) {w : V} (omega : Internal.Omega N.mem w) (regular : N.Regular) :
    ∃ graph, Internal.FunctionOn N.mem graph U.domain ∧
      ∀ i, N.mem i U.domain → ∃ prior value, N.Restricts graph i prior ∧
        Internal.At N.mem graph i value ∧ U.choices U.key i prior value :=
  U.class_recursion_of_wellOrdering omega regular (fun _ stage _ => N.wellOrdering choice stage)

end Turing.SquareRepresentation.SquareContext.ClassUpdate
