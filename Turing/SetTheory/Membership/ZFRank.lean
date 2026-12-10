module
public import Turing.SetTheory.Membership.ZF
public import Turing.SetTheory.Membership.RankStep
public import Turing.SetTheory.Membership.Hierarchy
@[expose] public section

namespace Turing.Logic.FirstOrder.ZFModel

theorem rank_unique {V : Type} {E : V → V → Prop} (model : ZFModel E)
    {height a b : V} (left : Internal.RankLike E height a) (right : Internal.RankLike E height b) :
    a = b :=
  Turing.SetTheory.Membership.rank_unique (model.extensional (fun _ => height))
    model.pureSchemas.separation (model.foundation (fun _ => height)) left right

end Turing.Logic.FirstOrder.ZFModel
