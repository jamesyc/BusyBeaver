module
public import Turing.SetTheory.Coding.CodedElementarity
public import Turing.SetTheory.Coding.ElementarySets
public import Turing.SetTheory.Coding.ArgumentMaps
public import Turing.SetTheory.Coding.FiniteFormulaEncoding

/-! Recover a map preserving finite external formulas from its internal code. -/
@[expose] public section
namespace Turing.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.SetAssignments Turing.SetTheory.Coding.SetElementarity
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)

theorem _root_.Turing.SetTheory.Coding.SetAssignments.CodedElementary.decoded_elementary {d code : V}
    (coded : CodedElementary d code) :
    ∃ f : Domain E d → Domain E d, Encodes E d code f ∧ Turing.FirstOrder.MembershipFragment.Elementary (domainMem d) f := by
  obtain ⟨f, reads⟩ := (is_map_iff_encodes Turing.SetTheory.Coding.FoundationOperations.setOperations).mp ((mem_universe d code).mp coded.1)
  refine ⟨f, reads, fun formula values => ?_⟩
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, index, syntaxCode⟩ := encode_finite_formula formula ∅ empty
  obtain ⟨args, assignment⟩ := matching_arguments_exist values
  obtain ⟨images, matchesImages⟩ := matching_arguments_exist (f ∘ values)
  have law := coded.2 word syntaxCode.formed index syntaxCode.indexMem args
    (syntaxCode.arity.symm ▸ assignment.tuple) images (assignment.readsTuple reads matchesImages)
  exact (syntaxCode.evaluates assignment).symm.trans (law.trans (syntaxCode.evaluates matchesImages))

end Turing.SetTheory.Coding.FormulaWords
