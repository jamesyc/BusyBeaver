module
public import Turing.SetTheory.Coding.FoundationFormulaEncoding
public import Turing.FirstOrder.MembershipFragment

/-! Encode the finite membership fragment through the shared Foundation encoder. -/
@[expose] public section
namespace Turing.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem encode_finite_formula {n : Nat} (formula : Turing.FirstOrder.MembershipFragment.Formula n)
    (before : V) (old : IsFormulaWord before) :
    ∃ word index, EncodedPredicate (fun d v => formula.eval (fun x y => x.val ∈ y.val) v) before word index := by
  obtain ⟨word, index, code⟩ :=
    encode_foundation_formula (Turing.FirstOrder.MembershipFragment.toFormula formula) before old
  exact ⟨word, index, code.formed, code.earlierWord, code.indexMem, code.arity,
    fun assignment => (code.evaluates assignment).trans
      (Turing.FirstOrder.MembershipFragment.toFormula_eval formula _)⟩

end Turing.SetTheory.Coding.FormulaWords
