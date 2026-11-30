module
public import I0469.RankToI0
public import I0469.I0BoundedElementarity
public import I0469.RankCriticalHeight
public import I0469.ChoiceForcingConstructible
public import I0469.ChoiceForcingLimit

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Identity (Elementary)
open I0451.Logic.SetAssignments (CodedElementary restrictedGraph)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_mono)
open RankStage RelativeHierarchy InternalChoice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

/-- At the least embedding height the very same proper I₀ witness
extends the critical orbit cofinal in that height. -/
theorem minimal_rank_iteration (γ κ : Ordinal V) (closed : RankStatement.SuccClosed γ)
    {code : V} (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x)
    (least : ∀ α : Ordinal V, α < γ → ∀ k : V, CodedElementary (cumulativeLevel (α.succ.succ : V)) k →
      ∀ x ∈ cumulativeLevel (α.succ.succ : V), At E k x x)
    (below : κ < γ) (moves : ¬At E code (κ : V) κ) (before : ∀ x ∈ (κ : V), At E code x x)
    (dc : PointedDC V) :
    let W := cumulativeLevel (γ : V)
    let X := cumulativeLevel (γ.succ : V)
    let seed := restrictedGraph code W
    let U := derivedMeasure X code seed
    ∃ s ∈ X, CriticalOrbit (γ : V) (κ : V) code s ∧ ⋃ˢ range s = (γ : V) ∧
      ∃ w : Witness (γ : V) (κ : V) W X U seed, ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At E code x.val y ↔ y = (w.classMap x).val := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  letI := class_zf X
  let w := proper_witness_at_rank γ κ closed coded moved below moves before dc
  have graph := (canonical_collapse_rank γ closed coded moved dc).2.2
  have agrees (x : ConstructiblePoint X) (hx : x.val ∈ X) (y : V) :
      At E code x.val y ↔ y = (w.classMap x).val := (graph x.val hx y).symm.trans
    ⟨fun hit => (w.classMap_value x y hit).symm,fun eq => eq.symm ▸ w.classMap_at x⟩
  have naturals : (ω : V) ⊆ W := subset_trans (RankStatement.embedding_height_infinite γ coded moved) (ordinal_subset_level γ)
  have larger : W ⊆ X := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have wide : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  have fixed (i : ConstructiblePoint X) (hi : i ∈ (ω : ConstructiblePoint X)) : w.classMap i = i := by
    have n : i.val ∈ (ω : V) := (class_omega_val (X := X)) ▸ (show i.val ∈ (ω : ConstructiblePoint X).val from hi)
    have here := larger _ (naturals i.val n)
    exact Subtype.ext ((agrees i here i.val).mp (fixes_natural_ordinals (level_transitive γ.succ.succ) coded _ n (wide _ here))).symm
  obtain ⟨s,inside,orbit,supremum⟩ := least_rank_orbit γ κ closed naturals coded least below moves before rfl w.classMap_elementary fixed agrees
  exact ⟨s,inside,orbit,supremum,w,agrees⟩

/-- Choose the rank, its critical orbit, and the matching elementary
self-map of the constructible class simultaneously. In particular the
rank height really is the critical supremum required by Goldberg 6.21. -/
theorem rank_choice_critical_supremum (rank : V↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence)
    (dc : PointedDC V) :
    ∃ γ κ : Ordinal V, RankStatement.SuccClosed γ ∧ κ < γ ∧ ∃ code s : V,
      CodedElementary (cumulativeLevel (γ.succ.succ : V)) code ∧ ¬At E code (κ : V) κ ∧
      (∀ x ∈ (κ : V), At E code x x) ∧ CriticalOrbit (γ : V) (κ : V) code s ∧
      s ∈ cumulativeLevel (γ.succ : V) ∧ ⋃ˢ range s = (γ : V) ∧
      (let X := cumulativeLevel (γ.succ : V)
       letI := class_zf X
       PointedDC (ConstructiblePoint X) ∧ ∃ j : ConstructiblePoint X → ConstructiblePoint X,
         Elementary (· ∈ ·) j ∧ (∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At E code x.val y ↔ y = (j x).val)) := by
  obtain ⟨γ,closed,infinite,⟨code,coded,moved⟩,least⟩ := RankStatement.embedding_at_least_limit rank
  obtain ⟨κ,below,moves,before⟩ := rank_graph_has_critical γ closed coded moved
  obtain ⟨s,inside,orbit,supremum,w,agrees⟩ := minimal_rank_iteration γ κ closed coded moved least below moves before dc
  letI := class_zf (cumulativeLevel (γ.succ : V))
  exact ⟨γ,κ,closed,below,code,s,coded,moves,before,orbit,inside,supremum,
    rank_constructible_pointed γ closed (subset_trans infinite (ordinal_subset_level γ)) rfl dc,w.classMap,w.classMap_elementary,agrees⟩

/-- If each critical-orbit length admits history-dependent choice after
forcing, countable cofinality supplies choice at the height itself. -/
theorem CriticalOrbit.history_choice {γ : Ordinal V} {κ code s : V} (orbit : CriticalOrbit (γ : V) κ code s)
    (cofinal : ⋃ˢ range s = (γ : V)) (dc : PointedDC V)
    (short : ∀ n ∈ (ω : V), OrdinalChoice.HistoryChoice (znth s n)) : OrdinalChoice.HistoryChoice (γ : V) := by
  have seq : Seq s := ⟨IsFunction.of_mem orbit.indexed,ω,domain_eq_of_mem_function orbit.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)
  have small (n : V) (hn : n ∈ (ω : V)) : znth s n ∈ (γ : V) :=
    (mem_of_mem_functions orbit.indexed (seq.znth (len.symm ▸ hn))).2
  apply OrdinalChoice.history_choice_of_cofinal γ (znth s) (by definability) dc
    (fun n hn => γ.ordinal.of_mem (small n hn)) (fun n hn => γ.ordinal.toIsTransitive.transitive _ (small n hn))
    (fun n hn => (γ.ordinal.of_mem (small _ (ω_succ_closed hn))).toIsTransitive.transitive _ (orbit.increasing n hn)) _ short
  intro i hi
  obtain ⟨z,hz,member⟩ := mem_sUnion_iff.mp (cofinal.symm ▸ hi)
  obtain ⟨n,hit⟩ := mem_range_iff.mp hz
  exact ⟨n,(mem_of_mem_functions orbit.indexed hit).1,(seq.znth_eq_of_mem hit).symm ▸ member⟩

end PalomarI0469.I0Witness
