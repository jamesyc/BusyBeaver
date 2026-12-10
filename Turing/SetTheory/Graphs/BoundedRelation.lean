module
public import Turing.SetTheory.Graphs.FoundationSyntax
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

@[expose] public section
namespace Turing.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def boundedRelationGraph (A B : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) : V :=
  sep (A ×ˢ B) (fun p => ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y) (by definability)

theorem mem_boundedRelationGraph {A B p : V} {R : V → V → Prop} {defined : ℒₛₑₜ-relation[V] R} :
    p ∈ boundedRelationGraph A B R defined ↔ p ∈ A ×ˢ B ∧ ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y := mem_sep_iff

theorem boundedRelationGraph_reads {A B x y : V} {R : V → V → Prop} {defined : ℒₛₑₜ-relation[V] R} :
    (⟨x, y⟩ₖ : V) ∈ boundedRelationGraph A B R defined ↔ x ∈ A ∧ y ∈ B ∧ R x y := by
  simp [mem_boundedRelationGraph, kpair_iff, and_assoc]

theorem pair_components_in {d x y : V} (tr : IsTransitive d) (mem : ⟨x,y⟩ₖ ∈ d) :
    x ∈ d ∧ y ∈ d := by
  have inside : ({x,y} : V) ∈ d := tr.transitive _ mem _ (by simp [kpair])
  exact ⟨tr.transitive _ inside _ (by simp),tr.transitive _ inside _ (by simp)⟩

end Turing.SetTheory.Graphs
