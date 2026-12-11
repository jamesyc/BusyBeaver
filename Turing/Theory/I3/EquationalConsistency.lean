module
public import Turing.Calculus.RelationEquations.EquationModelLaws
public import Turing.Theory.I3.RecoveredModel
public import Turing.Theory.I3.Completeness
public import Turing.Theory.I3.ChoiceSetup

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

open Turing

namespace Turing.Calculus.RelationEquations

open Turing.Theory.I3 Turing.Logic.FirstOrder Expanded Turing.SquareRepresentation.SetContextWithChoice

/-- A countable model of ZFC + I3 yields the class algebra in which the
native equations hold and the domain differs from the embedding. -/
theorem underivability_of_countable_zfci3_model {V : Type} {E : V → V → Prop}
    (enumerated : Listing V) (model : ZFCI3Model E) :
    ¬Derives Manifest.final (.const .D) (.const .J) := by
  obtain ⟨_, ⟨setup⟩⟩ := Turing.Theory.I3.choiceSetup_of_countable_model enumerated model
  exact EquationModel.underivability setup.axioms setup.nonempty setup.omega setup.rank setup.limit
    setup.mapping setup.elementary setup.minimum setup.edge setup.different

theorem equational_underivability_of_consistency (h : ZFCI3Consistent) :
    ¬Derives Manifest.final (.const .D) (.const .J) := by
  obtain ⟨V,E,⟨enumerated⟩,model⟩ := countable_zfci3_model_of_consistency h
  exact underivability_of_countable_zfci3_model enumerated model

theorem equational_underivability_iff_consistency :
    (¬Derives Manifest.final (.const .D) (.const .J)) ↔ ZFCI3Consistent :=
  ⟨consistency_of_equational_underivability,equational_underivability_of_consistency⟩

end Turing.Calculus.RelationEquations
