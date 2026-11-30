module
public import I0469.I0InverseReflectionSequence
public import I0451.Omega.ConcreteOmegaAlgebra
import Mathlib.Tactic.FinCases

public section
namespace PalomarI0469.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.Logic.SetAssignments (CodedElementary)
open I0451.Logic.ZFModel (cumulativeLevel)
open ZF207.OmegaInterpretation (add add_mem_omega add_succ succ_add)
open I0Witness SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each new critical point goes to the former one, and the entire old
critical orbit is shifted by one place. These extra requirements are
first-order with the original orbit as a set parameter. -/
@[expose] def OrbitFactor (D W κ s c k : V) : Prop :=
  CriticalFactor D c k ∧ value k W = W ∧ value k c = κ ∧
    ∀ i ∈ (ω : V), value k (znth s i) = znth s (SetTheory.succ i)

def orbitFactorDef : SetTheorySemisentence 6 :=
  “D W bound s c k. !criticalFactorDef D c k ∧ !value.dfn W k W ∧ !value.dfn bound k c ∧
    ∃ N, !isω N ∧ ∀ i ∈ N, ∃ next a b, !succ.dfn next i ∧ !znth.dfn a s i ∧ !znth.dfn b s next ∧ !value.dfn b k a”

theorem orbitFactor_defines : Defined (fun v : Fin 6 → V => OrbitFactor (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) orbitFactorDef :=
  .mk fun v => by simp [orbitFactorDef,OrbitFactor,criticalFactor_defines.iff,value.defined.iff,ω.defined.iff,succ.defined.iff,
    znth.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

private def rootsDef : SetTheorySemisentence 5 :=
  “D W top s b. ∃ c ∈ top, ∃ k, b ∈ c ∧ !orbitFactorDef D W top s c k”

private theorem roots_defines : Defined (fun v : Fin 5 → V => ∃ c ∈ v 2, ∃ k, v 4 ∈ c ∧ OrbitFactor (v 0) (v 1) (v 2) (v 3) c k) rootsDef :=
  .mk fun v => by simp [rootsDef,orbitFactor_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem orbit_factor_supply {j : V → V} (elementary : Elementary (· ∈ ·) j)
    {D W h s : V} (κ : Ordinal V) (dFixed : j D = D) (wFixed : j W = W) (wIn : W ∈ D)
    (fn : h ∈ D ^ D) (coded : CodedElementary D h) (reads : ∀ a ∈ D, value h a = j a)
    (rankIn : cumulativeLevel κ.val ⊆ D) (critIn : κ.val ∈ D) (moves : κ.val ∈ j κ.val)
    (fixes : ∀ u ∈ κ.val, value h u = u ∧ j u = u) (nat : ∀ i ∈ (ω : V), j i = i)
    (inD : ∀ i ∈ (ω : V), znth s i ∈ D) (step : ∀ i ∈ (ω : V), j (znth s i) = znth s (SetTheory.succ i)) :
    ∀ b ∈ κ.val, ∃ c ∈ κ.val, ∃ k, b ∈ c ∧ OrbitFactor D W κ.val s c k := by
  have slots (i : V) (hi : i ∈ (ω : V)) : znth (j s) i = j (znth s i) := by
    have law : j (znth s i) = znth (j s) (j i) := SetTheoryMap.preservesFunction elementary znth.defined ![s,i]
    rw [nat i hi] at law
    exact law.symm
  intro b hb
  apply (SetTheoryMap.relation elementary roots_defines ![D,W,κ.val,s,b]).mpr
  change ∃ c ∈ j κ.val, ∃ k, j b ∈ c ∧ OrbitFactor (j D) (j W) (j κ.val) (j s) c k
  rw [dFixed,wFixed,(fixes b hb).2]
  have nontrivial : value h κ.val ≠ κ.val := by
    rw [reads _ critIn]
    intro eq
    rw [eq] at moves
    exact mem_irrefl κ.val moves
  refine ⟨κ.val,moves,h,hb,⟨κ.ordinal,fn,coded,nontrivial,fun u hu => (fixes u hu).1,
    fixes_lower_rank elementary κ rankIn reads (fun u hu => (fixes u hu).2)⟩,
    (reads W wIn).trans wFixed,reads κ.val critIn,fun i hi => ?_⟩
  rw [slots i hi,slots _ (ω_succ_closed hi),step i hi]
  exact reads _ (inD _ (ω_succ_closed hi))

/-- A prefix of n factors sends the t-th old critical point to the
(t+n)-th point. Both indices are internally finite. -/
theorem prefix_on_orbit {D maps s : V} (sys : CarrierSystem D maps)
    (inD : ∀ t ∈ (ω : V), znth s t ∈ D)
    (shift : ∀ n ∈ (ω : V), ∀ t ∈ (ω : V), value (znth maps n) (znth s t) = znth s (SetTheory.succ t)) :
    ∀ n ∈ (ω : V), ∀ t ∈ (ω : V), value (inversePrefix D maps n) (znth s t) = znth s (add t n) := by
  have := inversePrefix_definable D maps
  apply naturalNumber_induction (fun n => ∀ t ∈ (ω : V), value (inversePrefix D maps n) (znth s t) = znth s (add t n)) (by definability)
  · intro t ht
    rw [inversePrefix_zero,ZF207.OmegaInterpretation.add_zero]
    exact value_of_entry (kpair_mem_identity_iff.mpr ⟨inD t ht,rfl⟩)
  · intro n hn ih t ht
    rw [prefix_apply sys hn (inD t ht),shift n hn t ht,ih _ (ω_succ_closed ht),succ_add t n hn,add_succ t n hn]

/-- Critical points in the source have exactly the prescribed cofinal
sequence of images. This avoids inferring cofinality from atomic
elementarity of the limit graph. -/
theorem inverse_value_on_critical_points {D W κ cuts maps s : V} (sys : CarrierSystem D maps)
    (rows : ∀ n ∈ (ω : V), OrbitFactor D W κ s (znth cuts n) (znth maps n))
    (grows : ∀ n ∈ (ω : V), znth cuts n ∈ znth cuts (SetTheory.succ n))
    (cutsIn : ∀ n ∈ (ω : V), znth cuts n ∈ D) (inD : ∀ i ∈ (ω : V), znth s i ∈ D) (starts : znth s 0 = κ)
    {n : V} (hn : n ∈ (ω : V)) :
    InverseValue D maps (znth cuts n) (znth s n) := by
  have later := ω_succ_closed hn
  have small (m : V) (hm : m ∈ (ω : V)) (late : SetTheory.succ n ⊆ m) :
      znth cuts n ∈ znth cuts m := cut_monotone (fun t ht => (rows t ht).1.1) grows later m hm late _ (grows n hn)
  have atNext := inverseValue_at sys later (cutsIn n hn) fun m hm late =>
    (rows m hm).1.2.2.2.2.1 _ (small m hm late)
  have atZero := prefix_on_orbit sys inD (fun i hi => (rows i hi).2.2.2) n hn 0 zero_mem_ω
  rw [ZF207.OmegaInterpretation.zero_add n hn,starts] at atZero
  rwa [prefix_apply sys hn (cutsIn n hn),(rows n hn).2.2.1,atZero] at atNext

/-- Choose the orbit-compatible roots inside the model using DC. On the
resulting inverse graph every orbit ordinal is an attained value. -/
theorem cofinal_inverse_graph {D W β s : V} (κ : Ordinal V) (rankIn : cumulativeLevel κ.val ⊆ D)
    (criticals : κ.val ⊆ D) (dc : InternalChoice.PointedDC V) (below : β ∈ κ.val)
    (inD : ∀ i ∈ (ω : V), znth s i ∈ D) (starts : znth s 0 = κ.val)
    (supply : ∀ b ∈ κ.val, ∃ c ∈ κ.val, ∃ k, b ∈ c ∧ OrbitFactor D W κ.val s c k) :
    ∃ δ : Ordinal V, β ∈ δ.val ∧ δ ≤ κ ∧ ∃ cuts maps J, δ.val = ⋃ˢ range cuts ∧ J ∈ D ^ cumulativeLevel δ.val ∧
      (∀ n ∈ (ω : V), OrbitFactor D W κ.val s (znth cuts n) (znth maps n) ∧
        (⟨znth cuts n,znth s n⟩ₖ : V) ∈ J) ∧
      (∀ x ∈ cumulativeLevel δ.val, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue D maps x y) ∧
      ∀ x ∈ cumulativeLevel δ.val, ∀ y ∈ cumulativeLevel δ.val,
        (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y) := by
  let R := OrbitFactor D W κ.val s
  have defined : ℒₛₑₜ-relation[V] R := by
    let σ : Fin 6 → SetTheorySemiterm V 2 := ![&D,&W,&κ.val,&s,#0,#1]
    refine ⟨(Rew.embSubsts σ) ▹ orbitFactorDef,fun v => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have env : Semiterm.val v id ∘ σ = ![D,W,κ.val,s,v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [env]
    simpa [R,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using (orbitFactor_defines (V := V)).iff ![D,W,κ.val,s,v 0,v 1]
  obtain ⟨cuts,maps,seq,len,above,rows⟩ := choose_factor_sequence R defined (fun _ _ h => h.1.2.1) dc below supply
  have factors (n : V) (hn : n ∈ (ω : V)) := (rows n hn).2.1.1
  have grow (n : V) (hn : n ∈ (ω : V)) := (rows n hn).2.2
  obtain ⟨δ,lt,le,sup,J,fn,reads,comp⟩ := inverse_limit_of_factor_sequence κ rankIn seq len above
    (fun n hn => ⟨(rows n hn).1,factors n hn,grow n hn⟩)
  have sys : CarrierSystem D maps := ⟨fun i hi => (factors i hi).2.1,fun i hi =>
    factor_comparisons (factors i hi).2.1 (factors i hi).2.2.1⟩
  refine ⟨δ,lt,le,cuts,maps,J,sup,fn,fun n hn => ⟨(rows n hn).2.1,?_⟩,reads,comp⟩
  have member : znth cuts n ∈ δ.val := by
    rw [sup]
    exact mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (seq.znth (len.symm ▸ ω_succ_closed hn)),grow n hn⟩
  exact (reads _ (RankStage.ordinal_subset_level δ _ member) _).mpr
    (inverse_value_on_critical_points sys (fun i hi => (rows i hi).2.1) grow
      (fun i hi => criticals _ (rows i hi).1) inD starts hn)

/-- Choosing the first critical point above the prescribed length ensures
that the inverse graph fixes γ and every element of γ, including internally
nonstandard ordinals. Thus naming γ in the reflected sentence is valid. -/
theorem inverse_fixes_length {D S maps J cuts γ : V} (sys : CarrierSystem S maps) (sub : D ⊆ S)
    (fn : J ∈ S ^ D) (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
    (factors : ∀ n ∈ (ω : V), CriticalFactor S (znth cuts n) (znth maps n))
    (grows : ∀ n ∈ (ω : V), znth cuts n ∈ znth cuts (SetTheory.succ n))
    (early : γ ∈ znth cuts 0) (owned : γ ∈ D) (tr : IsTransitive D) :
    value J γ = γ ∧ ∀ u ∈ γ, value J u = u := by
  have fixed (x : V) (hx : x ∈ D) (low : x ∈ znth cuts 0) : value J x = x := by
    have defn := inverseValue_at sys zero_mem_ω (sub x hx) fun m hm _ =>
      (factors m hm).2.2.2.2.1 x (cut_monotone (fun n hn => (factors n hn).1) grows zero_mem_ω m hm
        (by simpa only [zero_def] using empty_subset m) x low)
    have eq : value (inversePrefix S maps 0) x = x := by
      rw [inversePrefix_zero]
      exact value_of_entry (kpair_mem_identity_iff.mpr ⟨sub x hx,rfl⟩)
    exact (inverseValue_unique ((reads x hx _).mp (function_value_entry fn hx)) defn).trans eq
  exact ⟨fixed γ owned early,fun u hu => fixed u (tr.transitive γ owned u hu)
    ((factors 0 zero_mem_ω).1.toIsTransitive.transitive γ early u hu)⟩

end PalomarI0469.InverseReflection
