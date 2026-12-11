module
public import Turing.Arithmetic.OmegaZFC
public import Turing.Calibration.Truth.InternalGraphSoundness
public import Turing.Calibration.Interpretation.InternalTransport
public import Turing.Calibration.Interpretation.InterpretationFacts
public import Turing.Theory.I3.Calibration.ArithmeticTheoryModels
public import Foundation.FirstOrder.Incompleteness.StandardProvability

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Calibration

open Turing.Calculus.RelationEquations

open Turing.Logic.FirstOrder.Expanded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding CodedGraph

theorem model_distinction_excludes_refutation
    {V : Type} {E G : V → V → Prop} {L : Turing.SetTheory.Membership.ModelWithSchemas (Turing.Logic.FirstOrder.ZFCModel E) E (Binary E G)} {inhabited : Nonempty V}
    (D : OmegaDomain L inhabited)
    (distinct : (TermWords.stagedAlgebra (M := D.Points)).constant .D ≠
      TermWords.stagedAlgebra.constant .J) :
    ¬Bootstrapping.Provable arithmeticTheory (^⊥ : D.Points) := by
  obtain ⟨P,model⟩ := CodedGraph.Presentation.of_distinction D distinct
  obtain ⟨truth⟩ := CodedGraph.TruthTable.exists_table D P
  exact fun bad => truth.no_refutation D model (graph_refutation_of_arithmetic interpretation_facts bad)

end Turing.Calibration
