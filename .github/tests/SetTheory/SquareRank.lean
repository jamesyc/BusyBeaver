module
import Turing.SetTheory.Square.MembershipSchemas
import Turing.SetTheory.Membership.RankStep

open Turing.Calculus.RelationEquations Turing.SquareRepresentation Turing.SetTheory.Membership

example {A V : Type} {M : Algebra A} (N : SquareContext M V) (graph : V) :
    ∃ stage, AllPowers N.mem graph stage :=
  allPowers_exists N.operations N.pureSchemas.replacement graph
