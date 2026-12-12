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

/- The schema families may differ; neither is silently enlarged. -/
example {V : Type u} {E G : V → V → Prop} {base : Prop}
    {separationLanguage replacementLanguage : (V → V → Prop) → Prop}
    (ordinary : base) (schemas : Schemas E separationLanguage replacementLanguage) :
    GuardedArithmeticModel E G base separationLanguage replacementLanguage :=
  ⟨ordinary, schemas⟩

noncomputable example {V : Type u} {E G : V → V → Prop} {base : Prop}
    [GuardedArithmeticBase E base]
    {separationLanguage replacementLanguage : (V → V → Prop) → Prop}
    (model : GuardedArithmeticModel E G base separationLanguage replacementLanguage)
    (separationIncluded : ∀ r, Binary E G r → separationLanguage r)
    (replacementIncluded : ∀ r, Binary E G r → replacementLanguage r)
    (inhabited : Nonempty V) :
    Turing.SquareRepresentation.SquareContext (ClassRelation.algebra E G) V :=
  (model.fullSchemas separationIncluded replacementIncluded).squareContext inhabited
