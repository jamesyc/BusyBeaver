module
public import I0469.ChoiceForcingScheduleClosure
public import I0469.ChoiceForcingRankGeneric

public section
namespace PalomarI0469.SetForcing.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_defines)
open I0451.Logic.SetAssignments (atDef at_defines at_iff_mem_kpair)
open RankGround RankStage RankStatement SetTheoryClosure MembershipFormula
attribute [local instance] I0Witness.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def stageRowDef : SetTheorySemisentence 4 := toFormula rowFormula.restrictTo

private theorem stageRow_defines : Defined (fun v : Fin 4 → V => evalIn (v 3) rowFormula ![v 0,v 1,v 2]) stageRowDef := by
  refine .mk fun v => ?_
  have params : Fin.snoc ![v 0,v 1,v 2] (v 3) = v := by
    funext i
    have cases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl <;> rfl
  rw [evalIn,params]
  exact toFormula_eval _ _

private def scheduleTableDef : SetTheorySemisentence 4 :=
  “W h D seed. !I0Theory.functionGraph W D h ∧
    ∀ i ∈ h, ∀ r ∈ D, !atDef W i r ↔ !stageRowDef r i seed D”

private def Table (W h D seed : V) : Prop :=
  W ∈ D ^ h ∧ ∀ i ∈ h, ∀ r ∈ D, (⟨i,r⟩ₖ : V) ∈ W ↔ evalIn D rowFormula ![r,i,seed]

private theorem table_defines : ℒₛₑₜ-relation₄[V] Table via scheduleTableDef := by
  exact .mk fun v => by simp [scheduleTableDef,Table,I0Theory.functionGraph_defines.iff,
    at_defines.iff,at_iff_mem_kpair,stageRow_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- One outer set of rank at most λ contains all canonical rows of the
rank-ground recursion. Any outer elementary map fixing λ and the seed
fixes this table, including when λ is singular in the outer universe. -/
theorem outer_schedule (height : Ordinal V) (closed : SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height) :
    ∃ W ∈ cumulativeLevel height.succ.val, W ∈ cumulativeLevel height.val ^ height.val ∧
      (∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,ordinal_subset_level height _ hi⟩).val) ∧
      ∀ j : V → V, Elementary (· ∈ ·) j → j height.val = height.val → j seed.val = seed.val → j W = W := by
  let D := cumulativeLevel height.val
  let R (i r : V) := evalIn D rowFormula ![r,i,seed.val]
  have defR : ℒₛₑₜ-relation[V] R := by
    have test := stageRow_defines (V := V) |>.to_definable
    let slots : Fin 4 → (Fin 2 → V) → V := ![(fun e => e 1),(fun e => e 0),(fun _ => seed.val),(fun _ => D)]
    have defs (i : Fin 4) : (ℒₛₑₜ).DefinableFunction (slots i) := by
      have cases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
      rcases cases i with rfl | rfl | rfl | rfl <;> dsimp [slots] <;> definability
    exact Definable.substitution (f := slots) test defs
  let W := boundedRelationGraph height.val D R defR
  have edges (i r : V) : (⟨i,r⟩ₖ : V) ∈ W ↔ i ∈ height.val ∧ r ∈ D ∧ R i r := boundedRelationGraph_reads
  let row (i : V) (hi : i ∈ height.val) := scheduleRow seed ⟨i,ordinal_subset_level height i hi⟩
  have read (i : V) (hi : i ∈ height.val) (r : Points height) : R i r.val ↔ r = row i hi :=
    rank_schedule_row_read height seed r ⟨i,ordinal_subset_level height i hi⟩
  have fn : W ∈ D ^ height.val := by
    apply mem_function.intro (fun _ hz => (mem_boundedRelationGraph.mp hz).1)
    intro i hi
    refine ⟨(row i hi).val,(edges _ _).mpr ⟨hi,(row i hi).property,(read i hi _).mpr rfl⟩,fun y hy => ?_⟩
    obtain ⟨_,inside,atY⟩ := (edges _ _).mp hy
    exact congrArg Subtype.val ((read i hi ⟨y,inside⟩).mp atY)
  have table : Table W height.val D seed.val := ⟨fn,fun i hi r hr => (edges _ _).trans (by simp only [hi,hr,true_and,R])⟩
  have small : W ∈ cumulativeLevel height.succ.val := by
    rw [level_succ,mem_power_iff]
    intro p hp
    obtain ⟨i,hi,r,hr,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact RelativeHierarchy.pair_at_limit height closed (ordinal_subset_level height _ hi) hr
  letI := IsFunction.of_mem fn
  refine ⟨W,small,fn,fun i hi => value_of_entry ((edges _ _).mpr ⟨hi,(row i hi).property,(read i hi _).mpr rfl⟩),
    fun j elem hFix seedFix => ?_⟩
  have dFix : j D = D := (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![height.val]).trans (congrArg cumulativeLevel hFix)
  have mapped := (SetTheoryMap.relation elem table_defines ![W,height.val,D,seed.val]).mp table
  change Table (j W) (j height.val) (j D) (j seed.val) at mapped
  rw [hFix,dFix,seedFix] at mapped
  exact function_ext mapped.1 fn fun i hi r hr hit => (table.2 i hi r hr).mpr ((mapped.2 i hi r hr).mp hit)

/-- Every set-sized initial segment built in the rank ground agrees
exactly, as a set of ordered pairs, with the outer table. -/
theorem outer_schedule_restriction (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,ordinal_subset_level height _ hi⟩).val)
    {w : Points height} (seq : Seq w) (len : Ordinal (Points height)) (dom : domain w = len.val)
    (rows : ∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i)) :
    W ↾ len.val.val = w.val := by
  let e := MembershipEndEmbedding.rankInclusion height
  letI := seq.1
  letI := IsFunction.of_mem fn
  have typed : w ∈ range w ^ len.val := dom ▸ IsFunction.mem_function w
  let η := (e.map_ordinal _ len.ordinal).toOrdinal
  have small : η < height := (ordinal_mem_level_iff η height).mp len.val.property
  have read (i : Points height) (hi : i ∈ len.val) : value W i.val = (value w i).val := by
    have low := height.ordinal.toIsTransitive.transitive _ small _ (show i.val ∈ η.val from hi)
    have inRank := scheduleRow_of_history seq (fun x h => rows x (dom ▸ h)) (dom.symm ▸ hi)
    exact (atW i.val low).trans (congrArg Subtype.val inRank.symm)
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨hit,i,hi,y,rfl⟩ := mem_restrict_iff.mp hz
    let t : Points height := ⟨i,(level_transitive height).transitive _ len.val.property _ hi⟩
    have mapped := (e.edge_iff w t (value w t)).mpr (function_value_entry typed (show t ∈ len.val from hi))
    have eq : y = (value w t).val := (value_of_entry hit).symm.trans (read t hi)
    exact (congrArg (fun a : V => (⟨i,a⟩ₖ : V) ∈ w.val) eq).mpr mapped
  · intro hz
    obtain ⟨t,ht,eq⟩ := (e.mem_image_iff z w).mp hz
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function typed _ ht)
    have low := height.ordinal.toIsTransitive.transitive _ small _ (show i.val ∈ η.val from hi)
    have equals : value W i.val = y.val := (read i hi).trans (congrArg Subtype.val (value_of_entry ht))
    rw [eq,e.map_kpair]
    exact kpair_mem_restrict_iff.mpr ⟨(congrArg (fun z : V => (⟨i.val,z⟩ₖ : V) ∈ W) equals).mp (function_value_entry fn low),hi⟩

/-- The truncation at each critical orbit index has rank at most that
index and moves to the truncation at the next orbit index. -/
theorem outer_orbit_prefixes (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : I0Witness.ClassOrbit height.val κ s j)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Points height) (small : seed.val ∈ cumulativeLevel κ)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,ordinal_subset_level height _ hi⟩).val)
    (fixed : j W = W) {n : V} (hn : n ∈ (ω : V)) {cut : Ordinal V}
    (index : cut.val = znth s n) (closed : SuccClosed cut) :
    W ↾ cut.val ∈ cumulativeLevel cut.succ.val ∧ j (W ↾ cut.val) = W ↾ (znth s (succ n)) := by
  refine ⟨?_,?_⟩
  · rw [level_succ,mem_power_iff]
    intro z hz
    obtain ⟨hit,i,hi,y,rfl⟩ := mem_restrict_iff.mp hz
    have hc : cut < height := (congrArg (fun x : V => x ∈ height.val) index).mpr (orbit.stages n hn)
    have low := height.ordinal.toIsTransitive.transitive _ hc _ hi
    let pt : Points height := ⟨i,ordinal_subset_level height _ low⟩
    have bounded := orbit_schedule_row_closure height elem orbit seed small n hn pt
      ((congrArg (fun x : V => i ∈ x) index).mp hi)
    letI := IsFunction.of_mem fn
    have read : y = (scheduleRow seed pt).val := (value_of_entry hit).symm.trans (atW _ low)
    exact RelativeHierarchy.pair_at_limit cut closed (ordinal_subset_level cut _ hi)
      ((congrArg (fun x : V => x ∈ cumulativeLevel cut.val) read).mpr
        ((congrArg (fun t : V => (scheduleRow seed pt).val ∈ cumulativeLevel t) index).mpr bounded))
  · have map : j (W ↾ cut.val) = (j W) ↾ (j cut.val) := SetTheoryMap.preservesFunction elem restrict.defined ![W,cut.val]
    exact map.trans (congrArg₂ (fun u k : V => u ↾ k) fixed ((congrArg j index).trans (orbit.shift n hn)))

end PalomarI0469.SetForcing.Iteration
