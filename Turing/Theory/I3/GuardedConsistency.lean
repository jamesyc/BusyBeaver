module
public import Turing.Equations.Guarded.ForwardModel
public import Turing.Equations.Guarded.SelectorExtension
public import Turing.Theory.I3.EquationalConsistency
@[expose] public section

namespace Turing.Equational

open Turing.Equations Turing.Logic.FirstOrder Turing.Logic.FirstOrder.Expanded
open Turing.SquareRepresentation.SetContext

theorem guarded_underivability_of_consistency (h : ZFCI3Consistent) :
    ¬ Derives (.app 1 []) (.app 0 []) := by
  obtain ⟨V,E,⟨enumerated⟩,model⟩ := Turing.Theory.I3.countable_zfci3_model_of_consistency h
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
  exact ForwardModel.underivability axioms nonempty omega realRank limit mapping elementary minimum edge different

theorem consistency_of_guarded_underivability (h : ¬ Derives (.app 1 []) (.app 0 [])) :
    Turing.Logic.FirstOrder.ZFCI3Consistent := by
  apply Turing.Equations.consistency_of_equational_underivability
  intro derives
  let M := Derives.termAlgebra
  let selectorExtension := M.selectorExtension M.SafeValue
  have model := M.selectorExtension_models M.SafeValue Derives.models_termAlgebra (NativeAlgebra.SafeValue.constructor M)
  have old := selectorExtension.models_final_of_preceding model
  have equality := Turing.Equations.Derives.sound selectorExtension old derives
  have same : Derives.classOf (.app 1 []) = Derives.classOf (.app 0 []) :=
    congrArg Prod.fst equality
  exact h (Derives.class_eq_iff.mp same)

/-- The ten guarded equations have exactly the consistency strength of
ZFC + I3 for their distinguished ground equation. -/
theorem guarded_underivability_iff_consistency :
    (¬ Derives (.app 1 []) (.app 0 [])) ↔ Turing.Logic.FirstOrder.ZFCI3Consistent :=
  ⟨consistency_of_guarded_underivability, guarded_underivability_of_consistency⟩

end Turing.Equational
