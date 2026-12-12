module
public import Turing.SetTheory.Coding.AssignmentCode
public import Foundation.FirstOrder.SetTheory.Z.Z

@[expose] public section
namespace Turing.SetTheory.Coding.FoundationOperations

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]


theorem setOperations : AssignmentCode.SetOperations (fun x y : V => x ∈ y) where
  extensionality := fun _ _ h => mem_ext_iff.mpr h
  unorderedPair := fun x y => ⟨{x,y}, fun z => by simp⟩
  update := by
    intro g old new
    let P : V → Prop := fun p => p ≠ old
    have hP : ℒₛₑₜ-predicate P := by unfold P; definability
    refine ⟨insert new (sep g P hP), fun p => ?_⟩
    simp [P, or_comm]

end Turing.SetTheory.Coding.FoundationOperations
