module
import Turing.SetTheory.Recursion.UnionHierarchy

set_option warningAsError true

assert_not_imported Turing.SetTheory.Classes.RelativeConstructibleSemantics
  Turing.SetTheory.Classes.RelativeConstructibleSemantics Turing.Theory.I0.Axiom

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Recursion


section OrdinalRecursion

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example (seed : V) (α : Ordinal V) :
    ∃ f : V, Seq f ∧ lh f = (α : V) ∧
      (∀ β ∈ (α : V), znth f β =
        (UnionHierarchy.construction power power.defined).result ![seed] β) ∧
      (UnionHierarchy.construction power power.defined).result ![seed] (α : V) =
        UnionHierarchy.step power seed f :=
  (UnionHierarchy.construction power power.defined).result_history ![seed] α

end OrdinalRecursion
