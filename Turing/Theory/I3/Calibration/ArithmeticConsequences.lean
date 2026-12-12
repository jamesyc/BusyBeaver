module
public import Turing.Theory.I3.NamedModels
public import Turing.Calibration.Filters.FilterReading
public import Turing.Calibration.Filters.ModelRecovery
public import Turing.Theory.I3.RecoveredModel
public import Turing.Arithmetic.OmegaPeano
public import Turing.Logic.Membership.Soundness

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Calibration

open Turing.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Entailment
open Turing.SquareRepresentation

theorem source_model_of_filterTheory {A : Type} [Nonempty A]
    [Tarski.Structure FilterLanguage A] [Tarski.Structure.Eq FilterLanguage A]
    (model : A↓[FilterLanguage] ⊧* filterTheory) :
    ∃ C : FilterModel A, Nonempty C.Domain ∧ Turing.Theory.I3.ZFCI3Model C.mem := by
  obtain ⟨C,N,membership⟩ := named_model_of_filterTheory model
  exact ⟨C,N.operations.inhabited,membership ▸ N.recovered_model⟩

def interpretArithmetic (φ : ArithmeticSentence) : FFL.FirstOrder.Sentence FilterLanguage :=
  interpretSentence (Turing.Logic.FirstOrder.readArithmetic φ)

theorem absorb_arithmetic {φ : ArithmeticSentence} (source : Turing.Theory.I3.ZFCI3Provable (Turing.Logic.FirstOrder.readArithmetic φ)) :
    filterTheory ⊢ interpretArithmetic φ := by
  apply Theory.Proof.complete
  apply consequence_iff_eq.mpr
  intro A _ _ _ model
  obtain ⟨C,⟨point⟩,sourceModel⟩ := source_model_of_filterTheory model
  let env := fun _ : Nat => point
  refine (interpretSentence_eval C _ (Turing.Logic.FirstOrder.readArithmetic_closed φ) env).mpr ?_
  obtain ⟨Γ,axioms,proof⟩ := source
  exact Turing.Logic.Membership.sound C.mem proof env (fun p hp => sourceModel p (axioms p hp) env)

end Turing.Calibration
