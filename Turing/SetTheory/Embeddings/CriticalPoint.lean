module
public import Turing.SetTheory.Embeddings.ClassGraph
public import Turing.Logic.RankSemantics

/-! Critical points require a shared ambient membership structure. -/
@[expose] public section

namespace Turing.SetTheory.Embeddings

variable {V : Type u} {E : V → V → Prop}
variable {domain codomain : V → Prop} {graph : V → V → Prop}

def ClassGraphEmbedding.IsCriticalPoint (j : ClassGraphEmbedding E E domain codomain graph)
    (point : Subtype domain) : Prop :=
  Turing.Logic.FirstOrder.Internal.OrdinalLike E point.val ∧ (j.map point).val ≠ point.val ∧
    ∀ x : Subtype domain, E x.val point.val → (j.map x).val = x.val

end Turing.SetTheory.Embeddings
