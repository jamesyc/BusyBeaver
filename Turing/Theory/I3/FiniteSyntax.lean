module
public import Turing.SetTheory.Membership.ExpandedZF
public import Turing.Theory.I3.Witness
public import Turing.SetTheory.Square.FromClassModel
public import Turing.SetTheory.Classes.ModelLocalEvaluation

open Turing.Logic.Membership

/-! Calibration of every fixed external finite-variable formula at an
arbitrary witness to the internally coded I₃ axiom in a model of ZF. -/
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder Expanded

universe u

theorem Witness.preserves_finite_formula {V : Type u} {E : V → V → Prop}
    (model : ZFModel E) {w height stage graph : V}
    (witness : Witness E w height stage graph)
    {arity : Nat} (formula : LocalFormula arity) (source target : Fin arity → V)
    (members : ∀ i, E (source i) stage)
    (mapped : ∀ i, Turing.SetTheory.Arithmetic.At E graph (source i) (target i)) :
    formula.eval E (fun x => E x stage) source ↔ formula.eval E (fun x => E x stage) target :=
  (squareContext (model.operations fun _ => w) model.schemas).embedding_preserves_local_between
    witness.omega witness.setGraph formula source target members mapped

end Turing.Theory.I3
