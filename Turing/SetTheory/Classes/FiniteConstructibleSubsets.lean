module
public import Turing.SetTheory.Classes.RelativeConstructibleClosure
public import Turing.FirstOrder.MembershipElementarity

/-! The finite membership fragment uses the common constructible hierarchy.
The adapter translates its formula and preserves the assignment's meaning. -/
@[expose] public section
namespace Turing.SetTheory.Classes
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.FormulaWords
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem subset_defined_by_fragment {S A : V} {n : Nat}
    (formula : Turing.FirstOrder.MembershipFragment.Formula (n+1))
    (params : Fin n → StagePoint S) (included : A ⊆ S)
    (meaning : ∀ a : StagePoint S, a.val ∈ A ↔ formula.eval (fun x y => x.val ∈ y.val) (Fin.cases a params)) :
    A ∈ definableSubsets S :=
  subset_defined_in_stage (Turing.FirstOrder.MembershipFragment.toFormula formula) params included
    (fun a => (meaning a).trans (Turing.FirstOrder.MembershipFragment.toFormula_eval formula _).symm)

end Turing.SetTheory.Classes
