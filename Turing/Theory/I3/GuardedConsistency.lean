module
public import Turing.Calculus.RelationEquations.Guarded.ForwardModel
public import Turing.Calculus.RelationEquations.Guarded.SelectorExtension
public import Turing.Theory.I3.EquationalConsistency

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Equational

open Turing.Calculus.RelationEquations Turing.Logic.FirstOrder Turing.Logic.FirstOrder.Expanded
open Turing.SquareRepresentation.SetContextWithChoice

theorem guarded_underivability_of_consistency (h : ZFCI3Consistent) :
    ¬ Derives (.app 1 []) (.app 0 []) := by
  obtain ⟨V,E,⟨enumerated⟩,model⟩ := Turing.Theory.I3.countable_zfci3_model_of_consistency h
  obtain ⟨_, ⟨setup⟩⟩ := Turing.Theory.I3.choiceSetup_of_countable_model enumerated model
  exact ForwardModel.underivability setup.axioms setup.nonempty setup.omega setup.rank setup.limit
    setup.mapping setup.elementary setup.minimum setup.edge setup.different

theorem consistency_of_guarded_underivability (h : ¬ Derives (.app 1 []) (.app 0 [])) :
    Turing.Theory.I3.ZFCI3Consistent := by
  apply Turing.Calculus.RelationEquations.consistency_of_equational_underivability
  intro derives
  let M := Derives.congruence.termAlgebra
  let selectorExtension := M.selectorExtension M.SafeValue
  have model := M.selectorExtension_models M.SafeValue Derives.models_termAlgebra (NativeAlgebra.SafeValue.constructor M)
  have old := selectorExtension.models_final_of_preceding model
  have equality := Turing.Calculus.RelationEquations.Derives.sound selectorExtension old derives
  have same : Derives.congruence.classOf (.app 1 []) = Derives.congruence.classOf (.app 0 []) :=
    congrArg Prod.fst equality
  exact h (Derives.congruence.class_eq_iff.mp same)

/-- The ten guarded equations have exactly the consistency strength of
ZFC + I3 for their distinguished ground equation. -/
theorem guarded_underivability_iff_consistency :
    (¬ Derives (.app 1 []) (.app 0 [])) ↔ Turing.Theory.I3.ZFCI3Consistent :=
  ⟨consistency_of_guarded_underivability, guarded_underivability_of_consistency⟩

end Turing.Equational
