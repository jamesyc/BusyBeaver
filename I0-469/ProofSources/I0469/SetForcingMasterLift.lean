module
public import I0469.SetForcingMasterFamily
public import I0469.ChoiceForcingLift
public import I0469.ChoiceForcingGlobalRankLift
public import I0469.SetForcingValueGraph

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_defines cumulativeLevel_mono cumulativeLevel_defined mem_cumulativeLevel)
open I0451.Logic.SetAssignments (CodedElementary at_iff_mem_kpair assignments mem_universe)
open I0451.AssignmentCode (At)
open SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def activeChildFormula : SetTheorySemisentence 3 :=
  “F y x. ∃ p ∈ F, ∃ pair, !kpair.dfn pair y p ∧ pair ∈ x”

private theorem activeChild_formula_defines : ℒₛₑₜ-relation₃[V] ActiveChild via activeChildFormula :=
  .mk fun v => by simp [activeChildFormula,ActiveChild,kpair.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def readsNamesFormula : SetTheorySemisentence 3 :=
  “F W g. !IsFunction.dfn g ∧ !domain.dfn W g ∧
    ∀ x ∈ W, ∃ y, !value.dfn y g x ∧
      ∀ z, z ∈ y ↔ ∃ a, !activeChildFormula F a x ∧ !value.dfn z g a”

private theorem readsNames_formula_defines : ℒₛₑₜ-relation₃[V] ReadsNames via readsNamesFormula :=
  .mk fun v => by simp [readsNamesFormula,ReadsNames,activeChild_formula_defines.iff,
    IsFunction.defined.iff,domain.defined.iff,value.defined.iff,eq_comm (a := domain _),
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def nameValueDef : SetTheorySemisentence 3 :=
  “z F x. ∃ W g, !IsTransitive.dfn W ∧ x ∈ W ∧ !readsNamesFormula F W g ∧ !value.dfn z g x”

theorem nameValue_defines : ℒₛₑₜ-function₂[V] nameValue via nameValueDef :=
  .mk fun v => by simp [nameValueDef,Valued,nameValue_iff,readsNames_formula_defines.iff,
    IsTransitive.defined.iff,value.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem nameValue_elementary {j : V → V} (elem : Elementary (· ∈ ·) j) (F a : V) :
    j (nameValue F a) = nameValue (j F) (j a) :=
  SetTheoryMap.preservesFunction elem nameValue_defines ![F,a]

@[expose] def IsProjectedFilter (F Q order π H : V) : Prop :=
  ∀ z, z ∈ H ↔ z ∈ Q ∧ ∃ p ∈ F, ∃ q, (⟨p,q⟩ₖ : V) ∈ π ∧ Refines order q z

def projectedFilterDef : SetTheorySemisentence 5 :=
  “F Q o pr H. ∀ z, z ∈ H ↔ z ∈ Q ∧ ∃ p ∈ F, ∃ q, ∃ pair next,
    !kpair.dfn pair p q ∧ !kpair.dfn next q z ∧ pair ∈ pr ∧ next ∈ o”

private theorem projectedFilter_defines :
    Defined (fun a : Fin 5 → V => IsProjectedFilter (a 0) (a 1) (a 2) (a 3) (a 4)) projectedFilterDef :=
  .mk fun v => by simp [projectedFilterDef,IsProjectedFilter,Refines,kpair.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

noncomputable def projectedFilterValue (F Q order π : V) : V :=
  sep Q (fun z => ∃ p ∈ F, ∃ q, (⟨p,q⟩ₖ : V) ∈ π ∧ Refines order q z) (by unfold Refines; definability)

theorem projectedFilterValue_reads (F Q order π : V) :
    IsProjectedFilter F Q order π (projectedFilterValue F Q order π) :=
  fun _ => mem_sep_iff

def projectedFilterValueDef : SetTheorySemisentence 5 := “out F Q o pr. !projectedFilterDef F Q o pr out”

theorem projectedFilterValue_defines : ℒₛₑₜ-function₄[V] projectedFilterValue via projectedFilterValueDef := by
  refine .mk fun v => ?_
  have eq : v 0 = projectedFilterValue (v 1) (v 2) (v 3) (v 4) ↔
      IsProjectedFilter (v 1) (v 2) (v 3) (v 4) (v 0) :=
    ⟨fun h => h.symm ▸ projectedFilterValue_reads _ _ _ _,fun h =>
      mem_ext_iff.mpr fun z => (h z).trans ((projectedFilterValue_reads _ _ _ _ z).symm)⟩
  simpa [projectedFilterValueDef,projectedFilter_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using eq.symm

theorem projectedFilterValue_elementary {e : V → V} (elem : Elementary (· ∈ ·) e) (F Q order π : V) :
    e (projectedFilterValue F Q order π) = projectedFilterValue (e F) (e Q) (e order) (e π) :=
  SetTheoryMap.preservesFunction elem projectedFilterValue_defines ![F,Q,order,π]

/-- The internal projected filter is determined by the original filter
and the checked restriction graph. An elementary map moves it with
those parameters. -/
theorem projectedFilter_elementary {e : V → V} (elem : Elementary (· ∈ ·) e)
    {F Q order π H J : V} (source : IsProjectedFilter F Q order π H)
    (target : IsProjectedFilter (e F) (e Q) (e order) (e π) J) : e H = J := by
  have mapped := (SetTheoryMap.relation elem projectedFilter_defines ![F,Q,order,π,H]).mp source
  change IsProjectedFilter (e F) (e Q) (e order) (e π) (e H) at mapped
  exact mem_ext_iff.mpr fun z => (mapped z).trans (target z).symm

theorem checked_projectedFilter {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V W) {P Q order π : V} (fn : π ∈ Q ^ P)
    {active projected : V → Prop} (inside : ∀ p, active p → p ∈ P)
    (projects : ∀ q, projected q ↔ q ∈ Q ∧ ∃ p, active p ∧ Refines order (value π p) q)
    {F H : W} (full : ∀ x, x ∈ F ↔ ∃ p, active p ∧ x = j.toEmbedding p)
    (prefixRead : ∀ x, x ∈ H ↔ ∃ q, projected q ∧ x = j.toEmbedding q) :
    IsProjectedFilter F (j.toEmbedding Q) (j.toEmbedding order) (j.toEmbedding π) H := by
  intro z
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := (prefixRead _).mp hz
    obtain ⟨inQ,p,hp,pq⟩ := (projects q).mp hq
    exact ⟨(j.mem_iff _ _).mpr inQ,_,(full _).mpr ⟨p,hp,rfl⟩,j.toEmbedding (value π p),
      (j.edge_iff π _ _).mpr (function_value_entry fn (inside p hp)),(j.edge_iff order _ _).mpr pq⟩
  · rintro ⟨inQ,x,hx,y,entry,below⟩
    obtain ⟨q,hq,rfl⟩ := (j.mem_image z Q).mp inQ
    obtain ⟨p,hp,rfl⟩ := (full x).mp hx
    have named := (j.edge_iff π p _).mpr (function_value_entry fn (inside p hp))
    have eq := IsFunction.unique (hf := IsFunction.of_mem (j.map_function fn)) entry named
    exact (prefixRead _).mpr ⟨q,(projects _).mpr ⟨hq,p,hp,(j.edge_iff order _ _).mp (eq ▸ below)⟩,rfl⟩

private def restrictReads (f P a : V) : Prop := ∀ p ∈ P, value f p = p ↾ a

private def restrictReadsDef : SetTheorySemisentence 3 :=
  “f P a. ∀ p ∈ P, ∃ q, !value.dfn q f p ∧ !restrict.dfn q p a”

private theorem restrictReads_defines : ℒₛₑₜ-relation₃[V] restrictReads via restrictReadsDef :=
  .mk fun v => by simp [restrictReadsDef,restrictReads,value.defined.iff,restrict.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- The restriction graph moves elementarily with the condition set
and index, even at the full inverse limit. -/
theorem restrictionGraph_elementary {j : V → V} (elem : Elementary (· ∈ ·) j)
    {P Q a : V} (src : Iteration.restrictionGraph P a ∈ Q ^ P)
    (dst : Iteration.restrictionGraph (j P) (j a) ∈ j Q ^ j P) :
    j (Iteration.restrictionGraph P a) = Iteration.restrictionGraph (j P) (j a) := by
  let f := Iteration.restrictionGraph P a
  let g := Iteration.restrictionGraph (j P) (j a)
  have mapped := (SetTheoryMap.relation elem I0Theory.functionGraph_defines ![f,Q,P]).mp src
  have reads : restrictReads (j f) (j P) (j a) :=
    (SetTheoryMap.relation elem restrictReads_defines ![f,P,a]).mp (fun p hp => Iteration.restrictionGraph_reads hp)
  letI := IsFunction.of_mem mapped
  apply function_ext mapped dst
  intro p hp q hq edge
  have same : q = value g p := (value_of_entry edge).symm.trans ((reads p hp).trans (Iteration.restrictionGraph_reads hp).symm)
  exact same.symm ▸ function_value_entry dst hp

/-- The checked tables of prefix condition sets, orders and restriction
graphs give one definable family of projected filters in the full
extension. Evaluating a prefix code commutes with the lifted map. -/
theorem projected_valuation_family {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e : MembershipEndEmbedding V W) {j : V → V} {L : W → W} (elem : Elementary (· ∈ ·) L)
    (checks : ∀ a, L (e.toEmbedding a) = e.toEmbedding (j a))
    {F : W} (fixF : L F = F) {height : V} (index : ∀ i ∈ height, j i ∈ height)
    (P order π : V → V) (dP : ℒₛₑₜ-function₁[V] P) (dO : ℒₛₑₜ-function₁[V] order) (dπ : ℒₛₑₜ-function₁[V] π)
    (moves : ∀ i ∈ height, j (P i) = P (j i) ∧ j (order i) = order (j i) ∧ j (π i) = π (j i)) :
    ∃ filter : W → W, (ℒₛₑₜ-function₁[W] filter) ∧
      (∀ i ∈ height, IsProjectedFilter F (e.toEmbedding (P i)) (e.toEmbedding (order i))
        (e.toEmbedding (π i)) (filter (e.toEmbedding i))) ∧
      ∀ i ∈ height, ∀ a : V,
        L (nameValue (filter (e.toEmbedding i)) (e.toEmbedding a)) =
          nameValue (filter (e.toEmbedding (j i))) (e.toEmbedding (j a)) := by
  let table (f : V → V) (d : ℒₛₑₜ-function₁[V] f) := functionGraphOver height f d
  have tableRead (f : V → V) (d : ℒₛₑₜ-function₁[V] f) (i : V) (hi : i ∈ height) :
      value (e.toEmbedding (table f d)) (e.toEmbedding i) = e.toEmbedding (f i) := by
    have edge (a : V) (ha : a ∈ height) : (⟨a,f a⟩ₖ : V) ∈ table f d :=
      (functionGraphOver_apply _ _ _ _ _).mpr ⟨ha,rfl⟩
    have fn : table f d ∈ range (table f d) ^ height :=
      functionGraphOver_function _ _ _ _ fun a ha => mem_range_of_kpair_mem (edge a ha)
    letI := IsFunction.of_mem (e.map_function fn)
    exact value_of_entry ((e.edge_iff _ _ _).mpr (edge i hi))
  let filter (x : W) := projectedFilterValue F (value (e.toEmbedding (table P dP)) x)
    (value (e.toEmbedding (table order dO)) x) (value (e.toEmbedding (table π dπ)) x)
  have filterDef : ℒₛₑₜ-function₁[W] filter := by
    have val (s : W) : ℒₛₑₜ-function₁[W] (fun x => value s x) :=
      DefinableFunction₂.comp (F := value) (DefinableFunction.const s) (DefinableFunction.projection 0)
    exact DefinableFunction₄.comp (F := projectedFilterValue) (hF := projectedFilterValue_defines.to_definable)
      (DefinableFunction.const F) (val (e.toEmbedding (table P dP))) (val (e.toEmbedding (table order dO)))
      (val (e.toEmbedding (table π dπ)))
  have form (i : V) (hi : i ∈ height) : filter (e.toEmbedding i) =
      projectedFilterValue F (e.toEmbedding (P i)) (e.toEmbedding (order i)) (e.toEmbedding (π i)) := by
    unfold filter
    rw [tableRead P dP i hi,tableRead order dO i hi,tableRead π dπ i hi]
  refine ⟨filter,filterDef,fun i hi => (form i hi).symm ▸ projectedFilterValue_reads F _ _ _,fun i hi a => ?_⟩
  have same : L (filter (e.toEmbedding i)) = filter (e.toEmbedding (j i)) := by
    rw [form i hi,form (j i) (index i hi),projectedFilterValue_elementary elem,fixF,
      checks (P i),checks (order i),checks (π i)]
    obtain ⟨p,o,q⟩ := moves i hi
    rw [p,o,q]
  rw [nameValue_elementary elem,same,checks a]

variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)

/-- Although the master only gives membership of each image condition,
the internal set coding the entire generic filter is fixed by the lift.
Its name is defined from the fixed order's condition set and top. -/
theorem genericLift_fixes_filter {j : V → V} (elem : Elementary (· ∈ ·) j) (fixQ : j Q = Q)
    (fixOrder : j order = order) (fixOne : j one = one) (master : ∀ p, G.holds p → G.holds (j p)) :
    ∃ F : GenericExtension tr G re,
      (∀ z, z ∈ F ↔ ∃ p, G.holds p ∧ z = check tr G re one p) ∧
      genericLift tr G re j elem fixQ fixOrder master F = F := by
  let A := activeImageName Q one (identity Q)
  let N := genericNameModel tr G re
  have agrees : j (identity Q) = identity Q :=
    (SetTheoryMap.preservesFunction elem identity.defined ![Q]).trans (congrArg identity fixQ)
  have fixed : j A = A := by
    have move := SetTheoryMap.preservesFunction elem activeImageName_defines ![Q,one,identity Q]
    change j A = activeImageName (j Q) (j one) (j (identity Q)) at move
    rwa [fixQ,fixOne,agrees] at move
  refine ⟨N.val A,fun z => ?_,(genericLift_mk tr G re j elem fixQ fixOrder master A).trans (congrArg N.val fixed)⟩
  change z ∈ N.val (activeImageName Q one (identity Q)) ↔ _
  rw [activeImageName_reads]
  exact exists_congr fun p => and_congr_right fun gp => by
    letI := IsFunction.of_mem (identity_mem_function Q)
    rw [value_of_entry (kpair_mem_identity_iff.mpr ⟨G.condition _ gp,rfl⟩)]

/-- A definable presentation by bounded-prefix codes makes the graph
of the lifted ambient map an internal set. Different codes for one
value give the same output by their agreement with the lift. -/
theorem graph_of_evaluated_codes {e : V → V} (elem : Elementary (· ∈ ·) e) {D codes : V}
    (fixD : e D = D) (eval image : V → V)
    (deval : ℒₛₑₜ-function₁[V] eval) (dimage : ℒₛₑₜ-function₁[V] image)
    (cover : ∀ x ∈ D, ∃ a ∈ codes, eval a = x)
    (agrees : ∀ a ∈ codes, image a = e (eval a)) :
    ∃ g ∈ D ^ D, ∀ x ∈ D, value g x = e x := by
  let relation (x y : V) := ∃ a ∈ codes, eval a = x ∧ image a = y
  have defined : ℒₛₑₜ-relation[V] relation := by unfold relation; definability
  let g := boundedRelationGraph D D relation defined
  have edge (x y : V) : (⟨x,y⟩ₖ : V) ∈ g ↔ x ∈ D ∧ y ∈ D ∧ relation x y :=
    boundedRelationGraph_reads
  have into (x : V) (hx : x ∈ D) : e x ∈ D := fixD ▸ (elem.mem_iff _ _).mp hx
  have graph (x : V) (hx : x ∈ D) : (⟨x,e x⟩ₖ : V) ∈ g := by
    obtain ⟨a,ha,rfl⟩ := cover x hx
    exact (edge _ _).mpr ⟨hx,into _ hx,a,ha,rfl,agrees a ha⟩
  have gf : g ∈ D ^ D := mem_function.intro (fun _ h => (mem_boundedRelationGraph.mp h).1) fun x hx => by
    refine ⟨e x,graph x hx,fun y hy => ?_⟩
    obtain ⟨a,ha,xEq,yEq⟩ := ((edge x y).mp hy).2.2
    exact yEq.symm.trans ((agrees a ha).trans (congrArg e xEq))
  letI := IsFunction.of_mem gf
  exact ⟨g,gf,fun x hx => value_of_entry (graph x hx)⟩

/-- Fixing the checked natural numbers fixes the finite rank and its
power set. The rank graph makes the induction internal. -/
theorem lifted_graph_fixes_finite_rank (height : Ordinal V) {e : V → V}
    (elem : Elementary (· ∈ ·) e) (large : Ordinal.ω < height)
    (fixNat : ∀ n ∈ (ω : V), e n = n) {g : V}
    (graph : ∀ x ∈ cumulativeLevel height.succ.succ.val, value g x = e x) :
    ∀ x ∈ cumulativeLevel (Ordinal.ω (V := V)).succ.val, e x = x := by
  have subsets {A x : V} (setFix : e A = A) (pointFix : ∀ y ∈ A, e y = y) (sub : x ⊆ A) : e x = x := by
    have image : e x ⊆ A := setFix ▸ (SetTheoryMap.relation elem Subset.defined_isSubsetOf ![x,A]).mp sub
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro en
      have fy := pointFix y (image y en)
      exact (elem.mem_iff y x).mpr (fy.symm ▸ en)
    · intro old
      have fy := pointFix y (sub y old)
      exact fy ▸ (elem.mem_iff y x).mp old
  let good (n : V) := ∀ x ∈ cumulativeLevel n, value g x = x
  have dGood : ℒₛₑₜ-predicate[V] good := by
    have := cumulativeLevel_defined (V := V)
    unfold good
    definability
  have small (n : V) (hn : n ∈ (ω : V)) : (IsOrdinal.nat hn).toOrdinal ≤ height.succ.succ :=
    (lt_trans (show (IsOrdinal.nat hn).toOrdinal < Ordinal.ω from hn) large).le.trans
      (height.lt_succ.le.trans height.succ.lt_succ.le)
  have all : ∀ n ∈ (ω : V), good n := by
    apply naturalNumber_induction good dGood
    · intro x hx
      have impossible : x ∈ (∅ : V) := RankStatement.level_zero (V := V) ▸ hx
      exact (not_mem_empty impossible).elim
    · intro n hn ih x hx
      let a := (IsOrdinal.nat hn).toOrdinal
      have sh := ω_succ_closed hn
      have sx : x ⊆ cumulativeLevel n := by
        change x ∈ cumulativeLevel a.succ.val at hx
        rwa [RankStage.level_succ,mem_power_iff] at hx
      have eq : e (cumulativeLevel n) = cumulativeLevel n :=
        (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![n]).trans (congrArg cumulativeLevel (fixNat n hn))
      have point (y : V) (hy : y ∈ cumulativeLevel n) : e y = y :=
        (graph y (cumulativeLevel_mono (small n hn) _ hy)).symm.trans (ih y hy)
      exact (graph x (cumulativeLevel_mono (small _ sh) _ hx)).trans (subsets eq point sx)
  let ωr := Ordinal.ω (V := V)
  have point (y : V) (hy : y ∈ cumulativeLevel ωr.val) : e y = y := by
    obtain ⟨n,hn,sub⟩ := (mem_cumulativeLevel ωr).mp hy
    have sh := ω_succ_closed hn
    let a := (IsOrdinal.nat hn).toOrdinal
    have inside : y ∈ cumulativeLevel a.succ.val := by
      rw [RankStage.level_succ,mem_power_iff]
      exact sub
    exact (graph y (cumulativeLevel_mono (small _ sh) _ inside)).symm.trans (all _ sh y inside)
  have fixω := SetTheoryMap.preservesFunction elem ω.defined (![] : Fin 0 → V)
  have eq : e (cumulativeLevel ωr.val) = cumulativeLevel ωr.val :=
    (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![ωr.val]).trans
      (congrArg cumulativeLevel (show e ωr.val = ωr.val from fixω))
  intro x hx
  rw [RankStage.level_succ,mem_power_iff] at hx
  exact subsets eq point hx

theorem function_mem_assignments {D g : V} (fn : g ∈ D ^ D) : g ∈ assignments D := by
  letI := IsFunction.of_mem fn
  apply (mem_universe _ _).mpr
  constructor
  · intro p hp s hs x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact (((I0451.Logic.SetAssignments.kpair_is_pair u v s).mp hs).2 x hx).elim
      (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  · intro x
    have edge := function_value_entry fn x.property
    exact ⟨_,(at_iff_mem_kpair _ _ _).mpr edge,fun _ h =>
      IsFunction.unique ((at_iff_mem_kpair _ _ _).mp h) edge⟩

/-- The lifted ℒ-set elementary map gives the exact strengthened
rank witness once its full λ+2 restriction has a ground code. -/
theorem strengthened_of_lifted_graph (height : Ordinal V) {e : V → V}
    (elem : Elementary (· ∈ ·) e) (fixHeight : e height.val = height.val)
    (fixedWords : ∀ x ∈ cumulativeLevel (Ordinal.ω (V := V)).succ.val, e x = x)
    (choice : OrdinalChoice.HistoryChoice height.val)
    {g : V} (fn : g ∈ cumulativeLevel height.succ.succ.val ^ cumulativeLevel height.succ.succ.val)
    (graph : ∀ x ∈ cumulativeLevel height.succ.succ.val, value g x = e x)
    (moves : ∃ x ∈ cumulativeLevel height.succ.succ.val, e x ≠ x) :
    V↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  let D := cumulativeLevel height.succ.succ.val
  have succHeight : e height.succ.val = height.succ.val := by
    have map := SetTheoryMap.preservesFunction elem succ.defined ![height.val]
    change e height.succ.val = SetTheory.succ (e height.val) at map
    rwa [fixHeight] at map
  have double : e height.succ.succ.val = height.succ.succ.val := by
    have map := SetTheoryMap.preservesFunction elem succ.defined ![height.succ.val]
    change e height.succ.succ.val = SetTheory.succ (e height.succ.val) at map
    rwa [succHeight] at map
  have fixed : e D = D := (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![height.succ.succ.val]).trans
    (congrArg cumulativeLevel double)
  letI := IsFunction.of_mem fn
  have coded : CodedElementary D g :=
    ⟨function_mem_assignments fn,RankForcing.coded_global_restriction elem fixed fn graph fixedWords⟩
  obtain ⟨x,hx,nontriv⟩ := moves
  refine OrdinalChoice.models_strengthened.mpr ⟨height,g,choice,coded,x,hx,fun hit => ?_⟩
  exact nontriv ((graph x hx).symm.trans (value_of_entry ((at_iff_mem_kpair _ _ _).mp hit)))

/-- From the actual master lift and a definable presentation of its
bounded-prefix codes, the full λ+2 embedding is a checked witness to
the strengthened rank sentence in the same generic extension. -/
theorem strengthened_of_master_with_codes {j : V → V} (elem : Elementary (· ∈ ·) j)
    (fixQ : j Q = Q) (fixOrder : j order = order) (fixOne : j one = one)
    (master : ∀ p, G.holds p → G.holds (j p)) (inside : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
    (height : Ordinal V) (fixHeight : j height.val = height.val) (large : Ordinal.ω < height)
    (fixedNat : ∀ n ∈ (ω : V), j n = n) (moved : ∃ x ∈ height.val, j x ≠ x)
    (long : letI := generic_extension_zf tr G re inside top
      OrdinalChoice.HistoryChoice (check tr G re one height.val))
    (presentation : letI := generic_extension_zf tr G re inside top
      let J := checkEmbedding tr G re inside top
      let newHeight := (J.map_ordinal height.val height.ordinal).toOrdinal
      let D := cumulativeLevel newHeight.succ.succ.val
      let L := genericLift tr G re j elem fixQ fixOrder master
      ∃ C : GenericExtension tr G re, ∃ eval image : GenericExtension tr G re → GenericExtension tr G re,
        (ℒₛₑₜ-function₁[GenericExtension tr G re] eval) ∧ (ℒₛₑₜ-function₁[GenericExtension tr G re] image) ∧
          (∀ x ∈ D, ∃ a ∈ C, eval a = x) ∧ ∀ a ∈ C, image a = L (eval a)) :
    letI := generic_extension_zf tr G re inside top
    (GenericExtension tr G re)↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  letI := generic_extension_zf tr G re inside top
  let J := checkEmbedding tr G re inside top
  let newHeight := (J.map_ordinal height.val height.ordinal).toOrdinal
  let D := cumulativeLevel newHeight.succ.succ.val
  let L := genericLift tr G re j elem fixQ fixOrder master
  have elementary : Elementary (· ∈ ·) L := genericLift_elementary tr G re j elem fixQ fixOrder master
  have checks (x : V) : L (J.toEmbedding x) = J.toEmbedding (j x) :=
    genericLift_check tr G re j elem fixQ fixOrder master fixOne x
  have fixed : L newHeight.val = newHeight.val := (checks height.val).trans (congrArg J.toEmbedding fixHeight)
  have fixedSucc (h : Ordinal (GenericExtension tr G re)) (fh : L h.val = h.val) :
      L h.succ.val = h.succ.val :=
    (SetTheoryMap.preservesFunction elementary succ.defined ![h.val]).trans (congrArg SetTheory.succ fh)
  have fixD : L D = D :=
    (SetTheoryMap.preservesFunction elementary cumulativeLevel_defines ![newHeight.succ.succ.val]).trans
      (congrArg cumulativeLevel (fixedSucc newHeight.succ (fixedSucc newHeight fixed)))
  obtain ⟨C,eval,image,deval,dimage,cover,agree⟩ := presentation
  obtain ⟨g,fn,graph⟩ := graph_of_evaluated_codes elementary fixD eval image deval dimage cover agree
  have naturalL (n : GenericExtension tr G re) (hn : n ∈ (ω : GenericExtension tr G re)) : L n = n := by
    have checked : n ∈ J.toEmbedding (ω : V) := by rw [J.map_omega]; exact hn
    obtain ⟨a,ha,rfl⟩ := (J.mem_image n (ω : V)).mp checked
    exact (checks a).trans (congrArg J.toEmbedding (fixedNat a ha))
  have low : Ordinal.ω < newHeight := by
    have checked : J.toEmbedding (ω : V) ∈ J.toEmbedding height.val := (J.mem_iff _ _).mpr large
    rw [J.map_omega] at checked
    exact checked
  have fixes := lifted_graph_fixes_finite_rank newHeight elementary low naturalL graph
  obtain ⟨a,ha,ne⟩ := moved
  have contained : J.toEmbedding a ∈ D :=
    cumulativeLevel_mono (newHeight.lt_succ.le.trans newHeight.succ.lt_succ.le) _
      (RankStage.ordinal_subset_level newHeight _ ((J.mem_iff _ _).mpr ha))
  exact strengthened_of_lifted_graph newHeight elementary fixed fixes long fn graph
    ⟨J.toEmbedding a,contained,fun eq => ne (J.toEmbedding.injective ((checks a).symm.trans eq))⟩

end PalomarI0469.SetForcing
