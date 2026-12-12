module
import Turing.SetTheory.Square.FromClassModel

assert_not_imported Foundation Turing.Theory.ZF.Axioms Turing.SetTheory.Membership.ZFC

open Turing.Logic.FirstOrder.Expanded Turing.SetTheory.Membership Turing.SquareRepresentation

universe u v
noncomputable section

-- The semantic adapter accepts a carrier in any universe with explicit capabilities.
example {V : Type u} {E G : V → V → Prop} (operations : Operations E)
    (schemas : Schemas E (Binary E G)) :
    SquareContext (ClassRelation.algebra E G) V := squareContext operations schemas

-- Algebra labels and represented points are independent universe parameters.
example {A : Type u} {Point : Type v} (M : Turing.Calculus.RelationEquations.Algebra A)
    (S : Turing.SquareRepresentation M Point) :
    A → Point → Point → Prop := S.rel
