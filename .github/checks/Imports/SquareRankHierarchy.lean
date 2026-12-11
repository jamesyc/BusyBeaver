module
import Turing.SetTheory.Order.Cardinal
import Turing.SetTheory.Recursion.BoundedSelection

open Turing.Equations Turing.SquareRepresentation Turing.Logic.FirstOrder

variable {A V : Type} {M : Algebra A}

/-- A square with no Choice field can build the hierarchy at any internal ordinal. -/
example (N : SquareContext M V) {height : V} (ordinal : N.Ordinal height) :
    ∃ stage, N.Rank height stage := N.rank_exists ordinal

example (N : SquareContext M V) (a r : V) (order : N.WellOrderOn (Internal.At N.mem r) a) :
    ∃ height, N.Cardinal a height := N.cardinal_exists_of_wellOrder a r order

example (N : SquareContext M V) (U : SquareContext.ClassUpdate N) {w : V}
    (omega : Internal.Omega N.mem w) (regular : N.Regular)
    (orders : ∀ h s, N.Rank h s → ∃ r, N.WellOrderOn (Internal.At N.mem r) s) :
    ∃ graph, Internal.FunctionOn N.mem graph U.domain ∧
      ∀ i, N.mem i U.domain → ∃ prior value, N.Restricts graph i prior ∧
        Internal.At N.mem graph i value ∧ U.choices U.key i prior value :=
  U.class_recursion_of_wellOrdering omega regular orders

example (N : NamedModel M V) {height a b : V}
    (left : N.Rank height a) (right : N.Rank height b) : a = b :=
  N.rank_unique left right

example (N : SetContext M V) : Turing.SquareRepresentation M V := SetContext.square N
