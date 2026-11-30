module
public import I0469.ChoiceForcingRankGround
public import I0469.SetForcingCutoffs
public import I0469.SetForcingRankNames

@[expose] public section
namespace PalomarI0469.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.Logic.ZFModel (cumulativeLevel mem_cumulativeLevel)
open SetTheoryClosure SetForcing.Iteration I0Witness RelativeHierarchy
attribute [local instance] I0Witness.stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem orbit_inaccessible {height critical s : V} {j : V → V} (elem : Elementary (· ∈ ·) j)
    (o : ClassOrbit height critical s j) : ∀ n ∈ (ω : V), Inaccessible (znth s n) := by
  have := (inaccessible_defines (V := V)).to_definable
  apply naturalNumber_induction (fun n => Inaccessible (znth s n)) (by definability)
  · rw [o.first]
    let κ := o.criticalOrdinal.toOrdinal
    exact ⟨o.criticalOrdinal,omega_below_critical elem κ o.rises o.fixed,fun a ha g fn =>
      critical_bounds_rank_maps elem κ o.rises o.fixed (o.criticalOrdinal.of_mem ha).toOrdinal ha fn⟩
  · intro n hn ih
    exact o.shift n hn ▸ (SetTheoryMap.relation elem inaccessible_defines ![znth s n]).mp ih

theorem bound_on_small {k A g : V} (big : Inaccessible k) (small : A ∈ cumulativeLevel k)
    (fn : g ∈ k ^ A) : ∃ b ∈ k, range g ⊆ b := by
  obtain ⟨β,hβ,sub⟩ := (mem_cumulativeLevel big.1.toOrdinal).mp small
  by_cases pop : IsNonempty A
  · obtain ⟨p,projection,onto⟩ := subset_retraction sub pop
    obtain ⟨b,hb,bound⟩ := big.2.2 β hβ (compose p g) (compose_function projection fn)
    have same := compose_onto (mem_function_range_of_mem_function fn) onto rfl
    exact ⟨b,hb,same ▸ bound⟩
  · refine ⟨∅,big.1.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω,fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := mem_range_iff.mp hy
    exact (pop ⟨x,(mem_of_mem_functions fn hx).1⟩).elim

/-- Inside a transitive rank model of ZF the internal definition of
inaccessible uses that rank's own power sets and function graphs. -/
theorem inaccessible_in_rank (γ : Ordinal V) [Nonempty (Points γ)] [(Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (k : Points γ) (big : Inaccessible k.val) : Inaccessible k := by
  let P (x : V) := x ∈ cumulativeLevel γ.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (RankStage.level_transitive γ).transitive _ ha _ hb,
    by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γ))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e : SetForcing.MembershipEndEmbedding (Points γ) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq.symm ▸ h⟩ }
  have omegaIn : P (ω : V) := TransitiveClass.mem k.property big.2.1
  have omegaEq := TransitiveClass.omega_val (P := P) omegaIn
  have ord := (TransitiveClass.ordinal_iff (P := P) k).mpr big.1
  refine ⟨ord,show (ω : Points γ).val ∈ k.val from omegaEq.symm ▸ big.2.1,?_⟩
  intro β hβ g fn
  let idx := (ord.of_mem hβ).toOrdinal
  let K := big.1.toOrdinal
  have subset : (cumulativeLevel β).val ⊆ cumulativeLevel β.val := SetForcing.RankForcing.map_level_subset e idx
  have small : (cumulativeLevel β).val ∈ cumulativeLevel k.val :=
    subset_small K (RankStatement.level_in_level K (show β.val ∈ k.val from hβ)) subset
  obtain ⟨b,hb,rangeBound⟩ := bound_on_small big small ((class_function_iff (P := P) g _ k).mp fn)
  let t : Points γ := ⟨b,TransitiveClass.mem k.property hb⟩
  exact ⟨t,hb,(class_subset_iff (P := P) (range g) t).mpr ((class_range_val (P := P) g).symm ▸ rangeBound)⟩

theorem inaccessible_from_class (γ κ : Ordinal V) (closed : RankStatement.SuccClosed γ) (below : κ < γ)
    {X : V} (carrier : X = cumulativeLevel γ.succ.val) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (big : Inaccessible (⟨κ,class_ordinal X κ⟩ : ConstructiblePoint X)) : Inaccessible κ.val := by
  refine ⟨κ.ordinal,?_,fun β hβ g fn => bounds_from_class γ κ closed below carrier big.2.2
    (κ.ordinal.of_mem hβ).toOrdinal hβ fn⟩
  exact class_omega_val (X := X) ▸ (show (ω : ConstructiblePoint X).val ∈ κ.val from big.2.1)

/-- Cutoffs along the actual ambient critical orbit, with
inaccessibility evaluated in the ZF model V_γ. The orbit itself
need not belong to that rank. -/
theorem normalized_orbit_cutoffs (γ κ : Ordinal V) (closed : RankStatement.SuccClosed γ)
    [Nonempty (Points γ)] [(Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V} (carrier : X = cumulativeLevel γ.succ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elem : Elementary (· ∈ ·) j) {seq : ConstructiblePoint X}
    (o : ClassOrbit (⟨γ,class_ordinal X γ⟩ : ConstructiblePoint X) ⟨κ,class_ordinal X κ⟩ seq j) :
    ∀ n ∈ (ω : V), ∃ k : Points γ, k.val = znth seq.val n ∧ Inaccessible k := by
  intro n hn
  have readω := class_omega_val (X := X)
  have inside : n ∈ (ω : ConstructiblePoint X).val := readω.symm ▸ hn
  let m : ConstructiblePoint X := ⟨n,class_mem (ω : ConstructiblePoint X).property inside⟩
  have big := orbit_inaccessible elem o m inside
  have low := o.stages m inside
  let a := ((class_ordinal_iff (znth seq m)).mp big.1).toOrdinal
  have ordIn : a < γ := low
  let w : Points γ := ⟨a, (RankStage.ordinal_mem_level_iff a γ).mpr ordIn⟩
  have same : (⟨a,class_ordinal X a⟩ : ConstructiblePoint X) = znth seq m := Subtype.ext rfl
  exact ⟨w,class_znth_val seq m,inaccessible_in_rank γ w (inaccessible_from_class γ a closed ordIn carrier (same.symm ▸ big))⟩

/-- Every ordinal of the rank model is below one of its inaccessible
cutoffs. This conclusion quantifies over the rank model itself. -/
theorem cofinal_rank_cutoffs (γ κ : Ordinal V) (closed : RankStatement.SuccClosed γ)
    [Nonempty (Points γ)] [(Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V} (carrier : X = cumulativeLevel γ.succ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elem : Elementary (· ∈ ·) j) {seq : ConstructiblePoint X}
    (o : ClassOrbit (⟨γ,class_ordinal X γ⟩ : ConstructiblePoint X) ⟨κ,class_ordinal X κ⟩ seq j)
    (a : Ordinal (Points γ)) : ∃ b : Ordinal (Points γ), a < b ∧ Inaccessible b.val := by
  let P (x : V) := x ∈ cumulativeLevel γ.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (RankStage.level_transitive γ).transitive _ ha _ hb,
    by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γ))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let δ := ((TransitiveClass.ordinal_iff (P := P) a.val).mp a.ordinal).toOrdinal
  have small : δ < γ := (RankStage.ordinal_mem_level_iff δ γ).mp a.val.property
  let old : ConstructiblePoint X := ⟨δ,class_ordinal X δ⟩
  obtain ⟨n,hn,above⟩ := o.cofinal old small
  have finite : n.val ∈ (ω : V) := class_omega_val (X := X) ▸ (show n.val ∈ (ω : ConstructiblePoint X).val from hn)
  obtain ⟨k,hk,cut⟩ := normalized_orbit_cutoffs γ κ closed carrier elem o n.val finite
  refine ⟨cut.1.toOrdinal,?_,cut⟩
  change a.val.val ∈ k.val
  rw [hk,← class_znth_val seq n]
  exact above

end PalomarI0469.RankGround
