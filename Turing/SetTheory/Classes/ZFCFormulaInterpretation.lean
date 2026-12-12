module
public import Turing.SetTheory.Classes.ClassFormulaInterpretation
public import Turing.SetTheory.Forcing.ZFC

/-! Ordinary-model specialization of the generic class-formula interpretation. -/
@[expose] public section

namespace Turing.SquareRepresentation.SetContextWithChoice.OrdinaryContext

open Turing.Calculus.RelationEquations

open Turing.Logic.FirstOrder
variable {V : Type v} {E : V → V → Prop} (h : ZFCModel E) (inhabited : Nonempty V)

theorem base_definition {n : Nat} (f : Expanded.Formula V) (scope : Expanded.Bound f n) :
    (underlying h inhabited).square.Definable n
      (fun s => Expanded.eval E (fun _ _ => False) id f s) :=
  Expanded.ClassRelation.interpret_formula f scope

end Turing.SquareRepresentation.SetContextWithChoice.OrdinaryContext
