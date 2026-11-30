module
public import I0469.I0InverseReflectionRootChoice
public import I0469.OrdinalWitnessSelection
import Mathlib.Tactic.FinCases

public section
namespace PalomarI0469.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0Witness SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each genuine change of a coordinate of a tower lowers its critical
point. Foundation therefore fixes every coordinate from some internal
time onward, even on an externally ill-founded ω. -/
private theorem stabilizes {marks rows : V → V} (defMarks : ℒₛₑₜ-function₁[V] marks)
    (defRows : ℒₛₑₜ-function₁[V] rows)
    (step : ∀ s ∈ (ω : V), (marks (SetTheory.succ s) = marks s ∧ rows (SetTheory.succ s) = rows s) ∨
      marks (SetTheory.succ s) ∈ marks s) :
    ∃ t ∈ (ω : V), ∀ s ∈ (ω : V), t ⊆ s → rows s = rows t := by
  obtain ⟨A,values⟩ := replacement_exists (ω : V) marks defMarks
  let _ : IsNonempty A := ⟨marks 0,(values _).mpr ⟨0,zero_mem_ω,rfl⟩⟩
  obtain ⟨z,hz,minimum⟩ := SetTheory.foundation A
  obtain ⟨t,ht,rfl⟩ := (values _).mp hz
  let P (s : V) := t ⊆ s → marks s = marks t ∧ rows s = rows t
  have all : ∀ s ∈ (ω : V), P s := by
    apply naturalNumber_induction P (by unfold P; definability)
    · intro le
      rw [show t = 0 from subset_empty_iff_eq_empty.mp le]
      exact ⟨rfl,rfl⟩
    · intro s hs ih le
      rcases natural_below_successor ht hs le with eq | earlier
      · rw [eq]
        exact ⟨rfl,rfl⟩
      obtain ⟨same,val⟩ := ih earlier
      rcases step s hs with good | drop
      · exact ⟨good.1.trans same,good.2.trans val⟩
      · exact (minimum _ ((values _).mpr ⟨_,ω_succ_closed hs,rfl⟩) (same ▸ drop)).elim
  exact ⟨t,ht,fun s hs le => (all s hs le).2⟩

private theorem commonPrefix_definable (rows h : V) :
    ℒₛₑₜ-predicate[V] (fun n => ∃ t ∈ (ω : V), ∀ s ∈ (ω : V), t ⊆ s → ∀ i ∈ n, znth (znth rows s) i = znth h i) := by
  let law : SetTheorySemisentence 3 :=
    “n rows h. ∃ N, !isω N ∧ ∃ t ∈ N, ∀ s ∈ N, !isSubsetOf t s →
      ∀ i ∈ n, ∃ tower a, !znth.dfn tower rows s ∧ !znth.dfn a tower i ∧ !znth.dfn a h i”
  let slots : Fin 3 → SetTheorySemiterm V 1 := ![#0,&rows,&h]
  refine ⟨(Rew.embSubsts slots) ▹ law,fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have eq : Semiterm.val v id ∘ slots = ![v 0,rows,h] := by funext i; fin_cases i <;> rfl
  rw [eq]
  simp [law,ω.defined.iff,Subset.defined_isSubsetOf.iff,znth.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- Cramer's common part (Lemma 2.15). Its factors form a set sequence,
and every internally finite initial segment agrees with every sufficiently
late tower on all its coordinates at once. -/
theorem common_part_of_root_chain (marks rows : V)
    (step : ∀ s ∈ (ω : V), ∀ i ∈ (ω : V),
      (znth (znth marks (SetTheory.succ s)) i = znth (znth marks s) i ∧
       znth (znth rows (SetTheory.succ s)) i = znth (znth rows s) i) ∨
       znth (znth marks (SetTheory.succ s)) i ∈ znth (znth marks s) i) :
    ∃ h, Seq h ∧ lh h = (ω : V) ∧ ∀ n ∈ (ω : V), ∃ t ∈ (ω : V),
      ∀ s ∈ (ω : V), t ⊆ s → ∀ i ∈ n, znth (znth rows s) i = znth h i := by
  let Stable (i k : V) := k ∈ (ω : V) ∧ ∀ s ∈ (ω : V), k ⊆ s → znth (znth rows s) i = znth (znth rows k) i
  have defS : ℒₛₑₜ-relation[V] Stable := by unfold Stable; definability
  obtain ⟨time,defTime,select⟩ := definable_ordinal_selector Stable defS
  have chosen (i : V) (hi : i ∈ (ω : V)) : Stable i (time i) := by
    obtain ⟨k,hk,ok⟩ := stabilizes (marks := fun s => znth (znth marks s) i) (rows := fun s => znth (znth rows s) i)
      (by definability) (by definability) (fun s hs => step s hs i hi)
    exact ((select i).resolve_right (fun none => none.1 ⟨k,IsOrdinal.nat hk,hk,ok⟩)).2.1
  obtain ⟨h,seq,len,reads⟩ := sequence_of_natural_function (fun i : V => znth (znth rows (time i)) i) (by definability)
  refine ⟨h,seq,len,?_⟩
  let P (n : V) := ∃ t ∈ (ω : V), ∀ s ∈ (ω : V), t ⊆ s → ∀ i ∈ n, znth (znth rows s) i = znth h i
  apply naturalNumber_induction P (commonPrefix_definable rows h)
  · exact ⟨0,zero_mem_ω,fun _ _ _ i hi => (not_mem_empty (show i ∈ (∅ : V) from hi)).elim⟩
  · intro n hn ih
    obtain ⟨t,ht,earlier⟩ := ih
    obtain ⟨m,hm,tm,km⟩ := common_time ht (chosen n hn).1
    refine ⟨m,hm,fun s hs late i hi => ?_⟩
    rcases mem_succ_iff.mp hi with same | before
    · rw [same]
      exact ((chosen n hn).2 s hs (subset_trans km late)).trans (reads n hn).symm
    · exact earlier s hs (subset_trans tm late) i before

end PalomarI0469.InverseReflection
