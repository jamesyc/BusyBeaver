module
public import I0469.SetForcingDiagonalAgreement
public import I0469.ChoiceForcingRankGroundCritical

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.AssignmentCode (At)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_mono cumulativeLevel_defines)
open I0451.Logic.SetAssignments (CodedElementary restrictedGraph at_iff_mem_kpair)
open RankStage RelativeHierarchy I0Witness SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

private theorem transferred_orbit_supremum [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {j : A → A} {h c s : A} (o : ClassOrbit h c s j) {code u : B} (cf : IsFunction code)
    (step : ∀ n ∈ (ω : A), At (fun x y : B => x ∈ y) code
      (d.inclusion.toEmbedding (znth s n)) (d.inclusion.toEmbedding (znth s (succ n))))
    (trace : CriticalOrbit (d.inclusion.toEmbedding h) (d.inclusion.toEmbedding c) code u) :
    ⋃ˢ range u = d.inclusion.toEmbedding h := by
  let e := d.inclusion
  let f := e.toEmbedding
  have atN (n : A) : znth (f s) (f n) = f (znth s n) :=
    Subtype.ext ((class_znth_val (f s) (f n)).trans (class_znth_val s n).symm)
  have same (n : B) (hn : n ∈ (ω : B)) : znth u n = znth (f s) n := by
    apply naturalNumber_induction (fun z : B => znth u z = znth (f s) z) (by definability) _ _ n hn
    · have zero : f (0 : A) = (0 : B) := e.map_empty
      rw [trace.starts,← zero,atN,o.first]
    · intro t ht prev
      obtain ⟨n,ni,nt⟩ := (e.mem_image_iff t (ω : A)).mp (e.map_omega.symm ▸ ht)
      have one := (at_iff_mem_kpair _ _ _).mp (trace.follows t ht)
      have two := (at_iff_mem_kpair _ _ _).mp (step n ni)
      have input : znth u t = f (znth s n) := prev.trans ((congrArg (znth (f s)) nt).trans (atN n))
      rw [input] at one
      have found := IsFunction.unique (hf := cf) one two
      exact found.trans ((atN (succ n)).symm.trans (congrArg (znth (f s)) ((e.map_succ n).trans (congrArg succ nt).symm)))
  let seq : Seq u := ⟨IsFunction.of_mem trace.indexed,ω,domain_eq_of_mem_function trace.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function trace.indexed)
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro member
    obtain ⟨t,ht,xt⟩ := mem_sUnion_iff.mp member
    exact (e.map_ordinal h o.heightOrdinal).toIsTransitive.transitive _ (range_subset_of_mem_function trace.indexed t ht) _ xt
  · intro xh
    obtain ⟨a,ah,rfl⟩ := (e.mem_image_iff x h).mp xh
    obtain ⟨n,ni,rise⟩ := o.cofinal a ah
    have fn : f n ∈ (ω : B) := e.map_omega ▸ (e.mem_iff _ _).mpr ni
    have known := (same (f n) fn).trans (atN n)
    exact mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (seq.znth (len.symm ▸ fn)),known.symm ▸ (e.mem_iff _ _).mpr rise⟩

/-- Recover the proper witness at the very height and critical point
of the normalized diagonal, inside the model that contains its graph. -/
theorem DiagonalGround.proper_witness :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let code : B := ⟨k,extension_has_parameter Y k⟩
    ∃ (j : A → A) (h c s : A) (o : ClassOrbit h c s j), Elementary (· ∈ ·) j ∧ Seq s ∧
      (let γ := (e.map_ordinal h o.heightOrdinal).toOrdinal
       let κ := (e.map_ordinal c o.criticalOrdinal).toOrdinal
       let X := cumulativeLevel γ.succ.val
       let W := cumulativeLevel γ.val
       let g := restrictedGraph code W
       X = e.toEmbedding (carrierPoint Y) ∧ RankStatement.SuccClosed γ ∧
         CodedElementary (cumulativeLevel γ.succ.succ.val) code ∧
         (∃ a ∈ cumulativeLevel γ.succ.succ.val, ¬At (fun x y : B => x ∈ y) code a a) ∧
         ∃ w : Witness γ.val κ.val W X (derivedMeasure X code g) g,
           ∃ v ∈ X, CriticalOrbit γ.val κ.val code v ∧ ⋃ˢ range v = γ.val ∧
             ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At (fun a b : B => a ∈ b) code x.val y ↔ y = (w.classMap x).val) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  let C := carrierPoint Y
  let D := ℘ C
  let code : B := ⟨k,extension_has_parameter Y k⟩
  obtain ⟨j,el,reads,h,c,s,orbit,seq,rank⟩ := d.embedding
  let γ := (e.map_ordinal h orbit.heightOrdinal).toOrdinal
  let κ := (e.map_ordinal c orbit.criticalOrdinal).toOrdinal
  let η := ((class_ordinal_iff h).mp orbit.heightOrdinal).toOrdinal
  have sameOrdinal : (⟨η.succ,class_ordinal Y η.succ⟩ : A) = succ h := Subtype.ext (TransitiveClass.succ_val h).symm
  have agreement (z : V) (hz : z ⊆ Y) :=
    Iff.intro (extension_contains_class d.transitive k) (d.subsets z hz)
  have yrank : (cumulativeLevel (⟨η.succ,class_ordinal Y η.succ⟩ : A)).val = Y :=
    sameOrdinal.symm ▸ congrArg (fun x : A => x.val) rank.symm
  have sameNew : γ.succ.val = (⟨η.succ,class_ordinal (extensionBase Y k) η.succ⟩ : B) := Subtype.ext (TransitiveClass.succ_val (f h))
  have level : cumulativeLevel γ.succ.val = f C := by
    rw [sameNew]
    exact Subtype.ext (relative_rank_agreement (class_ordinal Y) (class_ordinal (extensionBase Y k)) η.succ Y yrank agreement)
  have low : cumulativeLevel h ⊆ C := by
    rw [show C = cumulativeLevel (succ h) from rank]
    exact cumulativeLevel_mono (le_of_lt orbit.heightOrdinal.toOrdinal.lt_succ)
  have belowPow (a : A) (ha : a ∈ h) : a ∈ D := by
    have inC := low a (ordinal_subset_level orbit.heightOrdinal.toOrdinal a ha)
    exact mem_power_iff.mpr (((TransitiveClass.transitive_iff C).mpr d.transitive).transitive a inC)
  have acts (a : A) (ha : a ∈ D) (y : V) : At (fun x y : V => x ∈ y) k a.val y ↔ y = (j a).val := by
    letI := IsFunction.of_mem d.graph
    have known := reads a ha
    refine ⟨fun hit => IsFunction.unique ((at_iff_mem_kpair _ _ _).mp hit) ((at_iff_mem_kpair _ _ _).mp known),?_⟩
    rintro rfl
    exact known
  have fixedC : j C = C := by
    have sh : j (succ h) = succ h := (SetTheoryMap.preservesFunction el succ.defined ![h]).trans (congrArg succ orbit.fixedHeight)
    have lev : j (cumulativeLevel (succ h)) = cumulativeLevel (j (succ h)) :=
      SetTheoryMap.preservesFunction el cumulativeLevel_defines ![succ h]
    exact (congrArg j rank).trans (lev.trans ((congrArg cumulativeLevel sh).trans rank.symm))
  have fixedD : j D = D := (SetTheoryMap.preservesFunction el power.defined ![C]).trans (congrArg (fun t : A => ℘ t) fixedC)
  have naturals := RankGround.omega_below_critical el orbit.criticalOrdinal.toOrdinal orbit.rises orbit.fixed
  have raw := coded_elementary_of_class_restriction el (fun n hn => orbit.fixed n
    (ordinal_subset_level orbit.criticalOrdinal.toOrdinal n (orbit.criticalOrdinal.toIsTransitive.transitive _ naturals _ hn))) fixedD d.graph acts
  have samePow : D.val = (℘ (f C)).val := (extension_power_agreement Y k).mpr agreement
  have coded : CodedElementary (cumulativeLevel γ.succ.succ.val) code := by
    rw [level_succ γ.succ,level]
    exact class_codedElementary_of_ambient (samePow ▸ raw)
  have bad : ¬At (fun x y : B => x ∈ y) code κ.val κ.val := by
    intro hit
    have eq := (acts c (belowPow c orbit.below) c.val).mp ((class_at_iff code κ.val κ.val).mp hit)
    exact mem_irrefl c ((congrArg (fun x : A => c ∈ x) (Subtype.ext eq : c = j c)).mpr orbit.rises)
  have before (z : B) (hz : z ∈ κ.val) : At (fun x y : B => x ∈ y) code z z := by
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff z c).mp hz
    have ca := orbit.heightOrdinal.toIsTransitive.transitive _ orbit.below _ ha
    exact (class_at_iff code (f a) (f a)).mpr ((acts a (belowPow a ca) a.val).mpr
      (congrArg (fun t : A => t.val) (orbit.fixed a (ordinal_subset_level orbit.criticalOrdinal.toOrdinal a ha))).symm)
  have closed : RankStatement.SuccClosed γ := by
    intro t th
    obtain ⟨a,ah,eq⟩ := (e.mem_image_iff t.val h).mp th
    obtain ⟨n,hn,rise⟩ := orbit.cofinal a ah
    let ξ := (orbit.heightOrdinal.of_mem (orbit.stages n hn)).toOrdinal
    have tξ : succ a ⊆ ξ.val := by
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | xa
      · exact rise
      · exact ξ.ordinal.toIsTransitive.transitive _ rise _ xa
    have inside : succ a ∈ h := lt_of_le_of_lt
      (show (orbit.heightOrdinal.of_mem ah).toOrdinal.succ ≤ ξ from tξ)
      (show ξ < orbit.heightOrdinal.toOrdinal from orbit.stages n hn)
    exact (congrArg (fun z : B => z ∈ f h) ((congrArg succ eq).trans (e.map_succ a).symm)).mpr ((e.mem_iff _ _).mpr inside)
  have dc := InternalChoice.models_iff_pointed.mp (d.model.models_set
    (show InternalChoice.pointedSentence ∈ RankChoiceTheory.theory from .inr (.inl rfl)))
  have moved : ∃ a ∈ cumulativeLevel γ.succ.succ.val, ¬At (fun x y : B => x ∈ y) code a a := by
    refine ⟨κ.val,?_,bad⟩
    rw [level_succ γ.succ,level]
    apply mem_power_iff.mpr
    have kc := low c (ordinal_subset_level orbit.heightOrdinal.toOrdinal c orbit.below)
    exact e.check_subset (((TransitiveClass.transitive_iff C).mpr d.transitive).transitive c kc)
  have ch : κ < γ := (e.mem_iff c h).mpr orbit.below
  let w := proper_witness_at_rank γ κ closed coded moved ch bad before dc
  have numbers := subset_trans (RankStatement.embedding_height_infinite γ coded moved) (ordinal_subset_level γ)
  obtain ⟨v,inside,trace⟩ := rank_critical_orbit γ κ closed numbers coded ch bad before
  have cf := (class_function_iff code (℘ (f C)) (℘ (f C))).mpr (samePow ▸ d.graph)
  have sup := transferred_orbit_supremum d orbit (IsFunction.of_mem cf) (fun n hn => by
    apply (class_at_iff code (f (znth s n)) (f (znth s (succ n)))).mpr
    exact (acts _ (belowPow _ (orbit.stages n hn)) _).mpr (congrArg (fun t : A => t.val) (orbit.shift n hn)).symm) trace
  have onCarrier := (canonical_collapse_rank γ closed coded moved dc).2.2
  refine ⟨j,h,c,s,orbit,el,seq,level,closed,coded,moved,w,v,inside,trace,sup,fun x hx y => ?_⟩
  exact (onCarrier x.val hx y).symm.trans ⟨fun hit => (w.classMap_value x y hit).symm,fun eq => eq.symm ▸ w.classMap_at x⟩

end PalomarI0469.SetForcing
