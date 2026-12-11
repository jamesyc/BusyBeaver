module
import Turing.SetTheory.Order.Cardinal
import Turing.SetTheory.Recursion.BoundedSelection

open Turing.Logic.Membership

open Turing.Calculus.RelationEquations Turing.SquareRepresentation Turing.Logic.FirstOrder
open Turing.SetTheory.Arithmetic (At FunctionOn Omega)

variable {A V : Type} {M : Algebra A}

/-- A square with no Choice field can build the hierarchy at any internal ordinal. -/
example (N : SquareContext M V) {height : V} (ordinal : N.Ordinal height) :
    ∃ stage, N.Rank height stage := N.rank_exists ordinal

example (N : SquareContext M V) (a r : V) (order : N.WellOrderOn (At N.mem r) a) :
    ∃ height, N.Cardinal a height := N.cardinal_exists_of_wellOrder a r order

example (N : SquareContext M V) (U : SquareContext.ClassUpdate N) {w : V}
    (omega : Omega N.mem w) (regular : N.Regular)
    (orders : ∀ h s, N.Rank h s → ∃ r, N.WellOrderOn (At N.mem r) s) :
    ∃ graph, FunctionOn N.mem graph U.domain ∧
      ∀ i, N.mem i U.domain → ∃ prior value, N.Restricts graph i prior ∧
        At N.mem graph i value ∧ U.choices U.key i prior value :=
  U.class_recursion_of_wellOrdering omega regular orders

example (N : NamedModel M V) {height a b : V}
    (left : N.Rank height a) (right : N.Rank height b) : a = b :=
  N.rank_unique left right

example (N : SetContextWithChoice M V) : Turing.SquareRepresentation M V := N.toSquareContext.square
