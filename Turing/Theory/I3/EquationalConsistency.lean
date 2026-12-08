module
public import Turing.Equations.EquationModelLaws
public import Turing.Theory.I3.RecoveredModel
public import Turing.Theory.I3.Completeness
@[expose] public section

open Turing

namespace Turing.Equations

open Turing.Theory.I3 Turing.Logic.FirstOrder Expanded Turing.SquareRepresentation.SetContext

/-- A countable model of ZFC + I3 yields the class algebra in which the
native equations hold and the domain differs from the embedding. -/
theorem underivability_of_countable_zfci3_model {V : Type} {E : V → V → Prop}
    (enumerated : Listing V) (model : ZFCI3Model E) :
    ¬Derives Manifest.final (.const .D) (.const .J) := by
  let v := enumerated.get 0
  have nonempty : Nonempty V := ⟨v⟩
  have ordinary : ZFCModel E := fun p hp => model p
    (hp.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have large : Internal.HasI3 E :=
    (SetFormula.holds_i3 (E := E) (env := fun _ => v)).mp (model _ (Or.inr (Or.inr rfl)) _)
  obtain ⟨G,axioms,minimum⟩ := OrdinaryContext.amenable_global_order ordinary nonempty enumerated
  obtain ⟨w,height,stage,j,omega,rank,limit,mapping,⟨x,y,_,_,edge,different⟩,elementary⟩ := large
  let ctx := axioms.context nonempty
  have realRank := ctx.rank_from_internal (axioms.ordinary.foundation (fun _ => ctx.empty)) rank
  exact EquationModel.underivability axioms nonempty omega realRank limit mapping elementary minimum edge different

theorem equational_underivability_of_consistency (h : ZFCI3Consistent) :
    ¬Derives Manifest.final (.const .D) (.const .J) := by
  obtain ⟨V,E,⟨enumerated⟩,model⟩ := countable_zfci3_model_of_consistency h
  exact underivability_of_countable_zfci3_model enumerated model

theorem equational_underivability_iff_consistency :
    (¬Derives Manifest.final (.const .D) (.const .J)) ↔ ZFCI3Consistent :=
  ⟨consistency_of_equational_underivability,equational_underivability_of_consistency⟩

end Turing.Equations
