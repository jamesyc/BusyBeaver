module
public import I0469.ChoiceFromAC
public import I0469.OrdinalChoice
public import I0469.SetTheoryClosure
public import Foundation.FirstOrder.SetTheory.Recursion

public section
namespace PalomarI0469.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (at_iff_mem_kpair)
open SetTheoryClosure (seq_function_into historySpace mem_historySpace)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ordinary choice in the ambient ZF model selects one successor for
each possible history. Foundation's ordinal recursion builds the chain. -/
theorem history_choice_of_ac (height : Ordinal V) (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) : HistoryChoice (height : V) := by
  classical
  intro Y r _ total
  let prior := historySpace (height : V) Y
  let legal := r ∩ (prior ×ˢ Y)
  have available (a f : V) (below : a ∈ (height : V)) (valid : f ∈ Y ^ a) : f ∈ domain legal := by
    obtain ⟨y, inY, next⟩ := total a below f valid
    have inside : f ∈ prior := mem_historySpace.mpr ⟨a, below, valid⟩
    exact mem_domain_of_kpair_mem (mem_inter_iff.mpr
      ⟨(at_iff_mem_kpair r f y).mp next, mem_prod_iff.mpr ⟨f, inside, y, inY, rfl⟩⟩ : (⟨f, y⟩ₖ : V) ∈ legal)
  obtain ⟨selected, included, picked⟩ := InternalChoice.choose_from_fibers choice legal
  let R (f y : V) := (⟨f, y⟩ₖ : V) ∈ selected ∨ (f ∉ domain legal ∧ y = ∅)
  have output (f : V) : ∃! y, R f y := by
    by_cases present : f ∈ domain legal
    · simpa [R, present] using picked f present
    · have none (y : V) : (⟨f, y⟩ₖ : V) ∉ selected := fun hit => present (mem_domain_of_kpair_mem (included _ hit))
      simp [R, none, present, existsUnique_eq]
  let F (f : V) : V := Classical.choose! (output f)
  have reads (f y : V) : y = F f ↔ R f y := Classical.choose!_eq_iff_right (output f)
  have defined : ℒₛₑₜ-function₁[V] F := by
    have graph : ℒₛₑₜ-relation[V] (fun y f => R f y) := by unfold R; definability
    exact graph.of_iff fun v => reads (v 1) (v 0)
  have follows {a f y : V} (below : a ∈ (height : V)) (valid : f ∈ Y ^ a) (hit : y = F f) :
      y ∈ Y ∧ At (fun x y : V => x ∈ y) r f y := by
    have pair := ((reads f y).mp hit).resolve_right (fun invalid => invalid.1 (available a f below valid))
    obtain ⟨edge, product⟩ := mem_inter_iff.mp (included _ pair)
    have belongs : f ∈ prior ∧ y ∈ Y := by simpa using product
    exact ⟨belongs.2, (at_iff_mem_kpair r f y).mpr edge⟩
  obtain ⟨g, attempt, length⟩ := Replacement.attempt_function_exists F defined height
  have domainAt (a : Ordinal V) (smaller : a ≤ height) (past : range (g ↾ (a : V)) ⊆ Y) :
      g ↾ (a : V) ∈ Y ^ (a : V) := by
    have sub : (a : V) ⊆ lh g := length.symm ▸ smaller
    simpa only [attempt.1.lh_restrict sub] using seq_function_into (attempt.1.restrict sub) past
  have invariant : ∀ a : Ordinal V, a ≤ height → range (g ↾ (a : V)) ⊆ Y := by
    let P (a : V) := a ⊆ (height : V) → range (g ↾ a) ⊆ Y
    apply transfinite_induction P (by unfold P; definability)
    intro a earlier smaller y found
    obtain ⟨i, edge⟩ := mem_range_iff.mp found
    obtain ⟨entry, inside⟩ := kpair_mem_restrict_iff.mp edge
    have low : i ∈ (height : V) := smaller i inside
    let b := (IsOrdinal.of_mem inside).toOrdinal
    have small : b ≤ height := le_of_lt low
    have prior := domainAt b small (earlier b inside small)
    exact (follows low prior ((attempt.2 i (length.symm ▸ low) y).mp entry)).1
  have all : range g ⊆ Y := by
    letI : IsFunction g := attempt.1.IsFunction
    have h := invariant height le_rfl
    rw [IsFunction.restrict_eq_self _ _ (by rw [attempt.1.domain_eq, length] <;> exact subset_refl _)] at h
    exact h
  refine ⟨g, length ▸ (seq_function_into attempt.1 all), fun a below x atX => ?_⟩
  let α := (IsOrdinal.of_mem below).toOrdinal
  have prior := domainAt α (le_of_lt below) (invariant α (le_of_lt below))
  exact (follows below prior ((attempt.2 a (length.symm ▸ below) x).mp ((at_iff_mem_kpair g a x).mp atX))).2

end PalomarI0469.OrdinalChoice
