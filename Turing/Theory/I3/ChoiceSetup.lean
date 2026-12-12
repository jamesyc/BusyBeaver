module
public import Turing.Arithmetic.OmegaZFC
public import Turing.SetTheory.Forcing.AmenableOrder
public import Turing.Theory.I3.NamedModels

open Turing.Logic.Membership

/-! The countable ZFC + I₃ setup for equational interpretations using
an amenable global order with definable minima. -/
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder Expanded
open Turing.SquareRepresentation.SetContextWithChoice

structure ChoiceSetup {V : Type} (E G : V → V → Prop) where
  nonempty : Nonempty V
  axioms : Turing.SetTheory.Membership.ModelWithSchemas (ZFCModel E) E (Binary E G)
  minimum : ClassMinimum E G
  omegaSet : V
  height : V
  stage : V
  embedding : V
  point : V
  image : V
  omega : Turing.SetTheory.Arithmetic.Omega E omegaSet
  rank : (axioms.contextWithChoice nonempty).Rank height stage
  limit : Turing.SetTheory.Arithmetic.Inductive E height
  mapping : Internal.FunctionInto E embedding stage stage
  elementary : Internal.InternallyElementaryOn E omegaSet stage embedding
  edge : Turing.SetTheory.Arithmetic.At E embedding point image
  different : point ≠ image

theorem choiceSetup_of_countable_model {V : Type} {E : V → V → Prop}
    (enumerated : Listing V) (model : ZFCI3Model E) :
    ∃ G, Nonempty (ChoiceSetup E G) := by
  let v := enumerated.get 0
  have inhabited : Nonempty V := ⟨v⟩
  obtain ⟨G, axioms, minimum⟩ := OrdinaryContext.amenable_global_order model.zfc inhabited enumerated
  obtain ⟨w, height, stage, j, omega, rank, limit, mapping, ⟨x, y, _, _, edge, different⟩,
    elementary⟩ := model.has_i3 (fun _ => v)
  let ctx := axioms.contextWithChoice inhabited
  have realRank := ctx.rank_from_internal (axioms.ordinary.zf.foundation (fun _ => ctx.empty)) rank
  exact ⟨G, ⟨⟨inhabited, axioms, minimum, w, height, stage, j, x, y, omega,
    realRank, limit, mapping, elementary, edge, different⟩⟩⟩

end Turing.Theory.I3
