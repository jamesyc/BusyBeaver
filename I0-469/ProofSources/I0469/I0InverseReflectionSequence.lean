module
public import I0469.I0InverseReflectionRoots
public import I0469.I0CarrierDiagramDefinition
public import I0469.InternalChoice

public section
namespace PalomarI0469.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.SetAssignments (CodedElementary codedElementary_defines at_iff_mem_kpair)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open I0451.AssignmentCode (Domain)
open SetTheoryClosure I0Witness

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def CriticalFactor (D c k : V) : Prop :=
  IsOrdinal c ∧ k ∈ D ^ D ∧ CodedElementary D k ∧ value k c ≠ c ∧
    (∀ u ∈ c, value k u = u) ∧ ∀ x ∈ cumulativeLevel c, value k x = x

def criticalFactorDef : SetTheorySemisentence 3 :=
  “D c k. !IsOrdinal.dfn c ∧ !I0Theory.functionGraph k D D ∧ !I0451.Logic.SetAssignments.codedElementaryDef D k ∧
    ¬!value.dfn c k c ∧ (∀ u ∈ c, !value.dfn u k u) ∧ ∃ L, !cumulativeLevelDef L c ∧ ∀ x ∈ L, !value.dfn x k x”

theorem criticalFactor_defines : ℒₛₑₜ-relation₃[V] CriticalFactor via criticalFactorDef := .mk fun v => by
  simp [criticalFactorDef,CriticalFactor,IsOrdinal.defined.iff,I0Theory.functionGraph_defines.iff,codedElementary_defines.iff,
    cumulativeLevel_defines.iff,value.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

theorem criticalFactor_definable (D : V) : ℒₛₑₜ-relation[V] (CriticalFactor D) := by
  let _ := (criticalFactor_defines (V := V)).to_definable
  exact DefinableRel₃.comp (P := CriticalFactor) (DefinableFunction.const D) (DefinableFunction.projection 0) (DefinableFunction.projection 1)

/-- A cutoff strictly below the critical point fixes all subsets of
its rank, including the rank itself. -/
theorem CriticalFactor.fixes_bounded_subsets {D c k a : V} (factor : CriticalFactor D c k)
    (below : a ∈ c) {x : V} (bounded : x ⊆ cumulativeLevel a) : value k x = x := by
  let α := (factor.1.of_mem below).toOrdinal
  have cap : α.succ ≤ factor.1.toOrdinal := Ordinal.subset_succ_iff.mpr below
  have inNext : x ∈ cumulativeLevel α.succ.val := by
    rw [RankStage.level_succ α]
    exact mem_power_iff.mpr bounded
  exact factor.2.2.2.2.2 x (cumulativeLevel_mono cap x inNext)

theorem SquareRootAt.factor {D W κ β A image B lower : V} (root : SquareRootAt D W κ β A image B lower) :
    ∃ c ∈ κ, ∃ k, β ∈ c ∧ CriticalFactor D c k := by
  obtain ⟨k,c,fn,elem,ord,below,above,moves,small,rank,_⟩ := root
  exact ⟨c,below,k,above,ord,fn,elem,moves,small,rank⟩

/-- Pointed DC collects the square-root choices in Cramer's Lemma 2.8
as two set sequences. Their critical points grow strictly below κ. -/
theorem choose_factor_sequence {D κ β : V} (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (typed : ∀ c k, R c k → k ∈ D ^ D) (dc : InternalChoice.PointedDC V) (below : β ∈ κ)
    (supply : ∀ b ∈ κ, ∃ c ∈ κ, ∃ k, b ∈ c ∧ R c k) :
    ∃ cuts maps, Seq cuts ∧ lh cuts = (ω : V) ∧ β ∈ znth cuts 0 ∧
      ∀ n ∈ (ω : V), znth cuts n ∈ κ ∧ R (znth cuts n) (znth maps n) ∧
        znth cuts n ∈ znth cuts (SetTheory.succ n) := by
  let tag (p : V) := R (kpair.π₁ p) (kpair.π₂ p)
  have defTag : ℒₛₑₜ-predicate[V] tag := by unfold tag; definability
  let T := sep (κ ×ˢ (D ^ D)) tag defTag
  have enters {c k : V} (hc : c ∈ κ) (valid : R c k) : (⟨c,k⟩ₖ : V) ∈ T :=
    mem_sep_iff.mpr ⟨mem_prod_iff.mpr ⟨c,hc,k,typed c k valid,rfl⟩,by simpa only [tag,kpair.π₁_kpair,kpair.π₂_kpair] using valid⟩
  let earlier := fun p q : V => kpair.π₁ p ∈ kpair.π₁ q
  let E := boundedRelationGraph T T earlier (by unfold earlier; definability)
  obtain ⟨c,hc,k,first,valid⟩ := supply β below
  have serial (p : V) (hp : p ∈ T) : ∃ q ∈ T, (⟨p,q⟩ₖ : V) ∈ E := by
    obtain ⟨t,ht,g,_,eq⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
    subst p
    obtain ⟨u,hu,f,lt,legal⟩ := supply t ht
    exact ⟨_,enters hu legal,boundedRelationGraph_reads.mpr ⟨hp,enters hu legal,by simpa only [earlier,kpair.π₁_kpair] using lt⟩⟩
  obtain ⟨s,fn,init,steps⟩ := dc E T _ (fun _ p => (mem_boundedRelationGraph.mp p).1) (enters hc valid) serial
  let row := fun n : V => value s n
  have inside (n : V) (hn : n ∈ (ω : V)) : row n ∈ T := (mem_of_mem_functions fn (function_value_entry fn hn)).2
  obtain ⟨cuts,seq,len,left⟩ := sequence_of_natural_function (fun n : V => kpair.π₁ (row n)) (by unfold row; definability)
  obtain ⟨maps,_,_,right⟩ := sequence_of_natural_function (fun n : V => kpair.π₂ (row n)) (by unfold row; definability)
  letI := IsFunction.of_mem fn
  have begins : row 0 = (⟨c,k⟩ₖ : V) := value_of_entry init
  refine ⟨cuts,maps,seq,len,by simpa only [left 0 zero_mem_ω,begins,kpair.π₁_kpair] using first,?_⟩
  intro n hn
  have ht := ω_succ_closed hn
  rw [left n hn,right n hn,left _ ht]
  have p := inside n hn
  obtain ⟨i,hi,g,_,eq⟩ := mem_prod_iff.mp (mem_sep_iff.mp p).1
  have bounded : kpair.π₁ (row n) ∈ κ := by rw [eq,kpair.π₁_kpair]; exact hi
  have next := steps n hn _ _ (function_value_entry fn hn) (function_value_entry fn ht)
  exact ⟨bounded,(mem_sep_iff.mp p).2,(boundedRelationGraph_reads.mp next).2.2⟩

theorem cut_monotone {cuts : V} (ord : ∀ n ∈ (ω : V), IsOrdinal (znth cuts n))
    (growth : ∀ n ∈ (ω : V), znth cuts n ∈ znth cuts (SetTheory.succ n)) {i : V} (hi : i ∈ (ω : V)) :
    ∀ m ∈ (ω : V), i ⊆ m → znth cuts i ⊆ znth cuts m := by
  apply naturalNumber_induction (fun m => i ⊆ m → znth cuts i ⊆ znth cuts m) (by definability)
  · intro before
    rw [show i = 0 from subset_empty_iff_eq_empty.mp before]
  · intro m hm ih below
    rcases natural_below_successor hi hm below with eq | before
    · rw [eq]
    · exact subset_trans (ih before) ((ord _ (ω_succ_closed hm)).toIsTransitive.transitive _ (growth m hm))

theorem factor_comparisons {D k : V} (fn : k ∈ D ^ D) (elem : CodedElementary D k) (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
    (x = y ↔ value k x = value k y) ∧ (x ∈ y ↔ value k x ∈ value k y) := by
  let E := fun a b : V => a ∈ b
  let l : Domain E D := ⟨x,hx⟩
  let r : Domain E D := ⟨y,hy⟩
  obtain ⟨f,graph,e⟩ := elem.decoded_elementary
  have atL := (graph.at_iff l _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hx))
  have atR := (graph.at_iff r _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hy))
  have eq := e (.eq 0 1 : I0451.Identity.Formula 2) ![l,r]
  have mem := e (.mem 0 1 : I0451.Identity.Formula 2) ![l,r]
  change l = r ↔ f l = f r at eq
  change x ∈ y ↔ (f l).val ∈ (f r).val at mem
  rw [atL,atR] at mem
  exact ⟨⟨fun same => same ▸ rfl,fun same => congrArg Subtype.val (eq.mpr (Subtype.ext (atL.trans (same.trans atR.symm))))⟩,mem⟩

/-- The supremum of the critical points is a smaller rank. Every point
in it is eventually fixed by the factors and therefore has a unique image
in the set-coded inverse limit. -/
theorem inverse_limit_of_factor_sequence {D β cuts maps : V} (κ : Ordinal V) (rankIn : cumulativeLevel κ.val ⊆ D)
    (seq : Seq cuts) (len : lh cuts = (ω : V)) (above : β ∈ znth cuts 0)
    (rows : ∀ n ∈ (ω : V), znth cuts n ∈ κ.val ∧ CriticalFactor D (znth cuts n) (znth maps n) ∧
      znth cuts n ∈ znth cuts (SetTheory.succ n)) :
    ∃ δ : Ordinal V, β ∈ δ.val ∧ δ ≤ κ ∧ δ.val = ⋃ˢ range cuts ∧ ∃ J ∈ D ^ cumulativeLevel δ.val,
      (∀ x ∈ cumulativeLevel δ.val, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue D maps x y) ∧
      ∀ x ∈ cumulativeLevel δ.val, ∀ y ∈ cumulativeLevel δ.val,
        (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y) := by
  have inRange (n : V) (hn : n ∈ (ω : V)) := mem_range_of_kpair_mem (seq.znth (len.symm ▸ hn))
  have index {t : V} (ht : t ∈ range cuts) : ∃ n ∈ (ω : V), znth cuts n = t := by
    obtain ⟨n,entry⟩ := mem_range_iff.mp ht
    exact ⟨n,len ▸ seq.lt_lh_of_mem entry,seq.znth_eq_of_mem entry⟩
  have ord (n : V) (hn : n ∈ (ω : V)) := (rows n hn).2.1.1
  have valid : IsOrdinal (⋃ˢ range cuts) := IsOrdinal.sUnion fun t ht => by
    obtain ⟨n,hn,rfl⟩ := index ht
    exact ord n hn
  let δ := valid.toOrdinal
  have bound : δ ≤ κ := by
    intro z hz
    obtain ⟨t,ht,zt⟩ := mem_sUnion_iff.mp hz
    obtain ⟨n,hn,rfl⟩ := index ht
    exact κ.ordinal.toIsTransitive.transitive _ (rows n hn).1 _ zt
  have sys : CarrierSystem D maps := ⟨fun n hn => (rows n hn).2.1.2.1,fun n hn =>
    factor_comparisons (rows n hn).2.1.2.1 (rows n hn).2.1.2.2.1⟩
  have fixed (x : V) (hx : x ∈ cumulativeLevel δ.val) :
      ∃ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → value (znth maps m) x = x := by
    obtain ⟨t,ht,sub⟩ := (mem_cumulativeLevel δ).mp hx
    obtain ⟨c,hc,tc⟩ := mem_sUnion_iff.mp ht
    obtain ⟨n,hn,rfl⟩ := index hc
    refine ⟨n,hn,fun m hm nm => ?_⟩
    have le := cut_monotone ord (fun i hi => (rows i hi).2.2) hn m hm nm
    exact (rows m hm).2.1.2.2.2.2.2 x ((mem_cumulativeLevel (ord m hm).toOrdinal).mpr ⟨t,le _ tc,sub⟩)
  obtain ⟨J,fn,reads,comp⟩ := inverse_limit_graph (subset_trans (cumulativeLevel_mono bound) rankIn) sys fixed
  exact ⟨δ,mem_sUnion_iff.mpr ⟨_,inRange 0 zero_mem_ω,above⟩,bound,rfl,J,fn,reads,comp⟩

theorem inverse_limit_of_critical_factors {D β : V} (κ : Ordinal V) (rankIn : cumulativeLevel κ.val ⊆ D)
    (dc : InternalChoice.PointedDC V) (below : β ∈ κ.val)
    (supply : ∀ b ∈ κ.val, ∃ c ∈ κ.val, ∃ k, b ∈ c ∧ CriticalFactor D c k) :
    ∃ δ : Ordinal V, β ∈ δ.val ∧ δ ≤ κ ∧ ∃ cuts maps J, δ.val = ⋃ˢ range cuts ∧
      (∀ n ∈ (ω : V), CriticalFactor D (znth cuts n) (znth maps n)) ∧ J ∈ D ^ cumulativeLevel δ.val ∧
      (∀ x ∈ cumulativeLevel δ.val, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue D maps x y) ∧
      ∀ x ∈ cumulativeLevel δ.val, ∀ y ∈ cumulativeLevel δ.val,
        (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y) := by
  obtain ⟨cuts,maps,seq,len,above,rows⟩ := choose_factor_sequence (CriticalFactor D) (criticalFactor_definable D) (fun _ _ h => h.2.1) dc below supply
  obtain ⟨δ,lt,le,sup,J,fn,reads,cmp⟩ := inverse_limit_of_factor_sequence κ rankIn seq len above rows
  exact ⟨δ,lt,le,cuts,maps,J,sup,fun n hn => (rows n hn).2.1,fn,reads,cmp⟩

/-- A single coded restriction of a nontrivial elementary self-map
provides every factor in the preceding construction. -/
theorem inverse_limit_of_restriction {j : V → V} (elementary : I0451.Identity.Elementary (· ∈ ·) j)
    {D W h β : V} (κ : Ordinal V) (dFixed : j D = D) (wFixed : j W = W)
    (fn : h ∈ D ^ D) (coded : CodedElementary D h) (reads : ∀ a ∈ D, value h a = j a)
    (lowerIn : (h ↾ W) ∈ D) (rankIn : cumulativeLevel κ.val ⊆ D) (critIn : κ.val ∈ D) (moves : κ.val ∈ j κ.val)
    (fixes : ∀ u ∈ κ.val, value h u = u ∧ j u = u) (below : β ∈ κ.val) (dc : InternalChoice.PointedDC V) :
    ∃ δ : Ordinal V, β ∈ δ.val ∧ δ ≤ κ ∧ ∃ cuts maps J, δ.val = ⋃ˢ range cuts ∧
      (∀ n ∈ (ω : V), CriticalFactor D (znth cuts n) (znth maps n)) ∧ J ∈ D ^ cumulativeLevel δ.val ∧
      (∀ x ∈ cumulativeLevel δ.val, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue D maps x y) ∧
      ∀ x ∈ cumulativeLevel δ.val, ∀ y ∈ cumulativeLevel δ.val,
        (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y) :=
  inverse_limit_of_critical_factors κ rankIn dc below fun b hb =>
    (square_root_of_restriction elementary dFixed wFixed fn coded reads lowerIn rankIn κ.ordinal critIn moves fixes hb critIn critIn).factor

end PalomarI0469.InverseReflection
