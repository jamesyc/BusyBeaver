module
public import Turing.SetTheory.Classes.FoundationFormulaWords
public import Turing.SetTheory.Graphs.FunctionFamilies

/-! Internally finite parameter tuples are the functions with a natural-number domain. -/
@[expose] public section
namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V]

theorem seq_function_into [V↓[ℒₛₑₜ] ⊧* 𝗭] {g Y : V} (seq : Seq g) (rangeIn : range g ⊆ Y) :
    g ∈ Y ^ lh g := by
  have graph := IsFunction.mem_function g (hf := seq.IsFunction)
  rw [seq.domain_eq] at graph
  exact mem_function_of_mem_function_of_subset graph rangeIn

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tupleUniverse_eq_histories (S : V) : tupleUniverse S = historySpace (ω : V) S := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_tupleUniverse, mem_historySpace]
  constructor
  · rintro ⟨seq, finite, bounded⟩
    exact ⟨lh t, finite, seq_function_into seq bounded⟩
  · rintro ⟨n, hn, fn⟩
    have seq : Seq t := ⟨IsFunction.of_mem fn, n, domain_eq_of_mem_function fn, IsOrdinal.nat hn⟩
    refine ⟨seq, (seq.lh_eq_of (domain_eq_of_mem_function fn)).symm ▸ hn, ?_⟩
    intro y hy
    obtain ⟨i, edge⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn edge).2

end Turing.SetTheory.Classes
