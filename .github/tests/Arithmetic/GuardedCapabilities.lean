module
import Turing.Arithmetic.OmegaContext

set_option warningAsError true

assert_not_imported Turing.Theory.ZF.Axioms Turing.SetTheory.ExpandedZFCContext
  Turing.Arithmetic.OmegaZF Turing.SetTheory.Square.SquareChoice

open Turing.Logic.FirstOrder Turing.Logic.FirstOrder.Expanded
open Turing.SetTheory.Membership

noncomputable example {V : Type} {E G : V → V → Prop}
    (ops : Operations E) (omega : ∃ w, Turing.SetTheory.Arithmetic.Omega E w)
    (schemas : Schemas E (Binary E G)) (inhabited : Nonempty V) :
    Turing.SquareRepresentation.SquareContext (ClassRelation.algebra E G) V :=
  GuardedArithmeticModel.squareContext
    (⟨⟨ops, omega⟩, schemas⟩ : GuardedArithmeticModel E G
      (Operations E ∧ ∃ w, Turing.SetTheory.Arithmetic.Omega E w)) inhabited
