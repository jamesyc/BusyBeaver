module
public import I0469.SetForcingPrefixPowers
public import I0469.SetForcingCheckedCarrier
public import I0469.SetForcingCarrierAgreement
public import I0469.ChoiceForcingGlobalRankLift
public import I0469.ChoiceForcingWidthRegularBounds

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
open I0451.Identity (Elementary)
open RelativeHierarchy RankStage SetTheoryClosure I0Witness OrdinalChoice
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem map_closed (e : MembershipEndEmbedding V W) (h : Ordinal V) (closed : RankStatement.SuccClosed h) :
    RankStatement.SuccClosed (e.map_ordinal h.val h.ordinal).toOrdinal := by
  intro a ha
  obtain ⟨b,hb,eq⟩ := (e.mem_image_iff a.val h.val).mp ha
  have hit := (e.mem_iff (succ b) h.val).mpr (closed (h.ordinal.of_mem hb).toOrdinal hb)
  exact (congrArg (fun t : W => succ t ∈ e.toEmbedding h.val) eq).mpr (e.map_succ b ▸ hit)

theorem power_rank_square (h : Ordinal V) (closed : RankStatement.SuccClosed h) (nat : (ω : V) ⊆ cumulativeLevel h.val) :
    let C := ℘ (cumulativeLevel h.val)
    ∃ q ∈ (C ×ˢ C) ^ C, range q = C ×ˢ C := by
  let Y := ℘ (cumulativeLevel h.val)
  letI := class_zf Y
  let C := carrierPoint Y
  obtain ⟨q,fn,onto⟩ := class_carrier_square C h closed nat (level_succ h).symm
  exact ⟨q.val,by simpa only [class_product_val,C,carrierPoint] using (class_function_iff q C (C ×ˢ C)).mp fn,
    (class_range_val q).symm.trans ((congrArg Subtype.val onto).trans (class_product_val C C))⟩

variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

theorem DiagonalGround.level_eq :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    ∀ a : Ordinal A, cumulativeLevel a.val ⊆ carrierPoint Y →
      d.inclusion.toEmbedding (cumulativeLevel a.val) = cumulativeLevel (d.inclusion.toEmbedding a.val) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  intro a cap
  let μ := ((class_ordinal_iff a.val).mp a.ordinal).toOrdinal
  have bound := (class_subset_iff _ _).mp cap
  have same := relative_rank_agreement (class_ordinal Y) (class_ordinal (extensionBase Y k)) μ (cumulativeLevel a.val).val
    rfl (fun x hx => Iff.intro (extension_contains_class d.transitive k) (d.subsets x (subset_trans hx bound)))
  exact Subtype.ext same.symm

/-- A regular ordinal below the carrier retains its regularity when the
diagonal is adjoined. A possible short function is itself a subset of the
carrier, so its original range bound applies to it. -/
private theorem DiagonalGround.regular_below :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    ∀ (h μ : Ordinal A), RankStatement.SuccClosed h → μ < h → cumulativeLevel h.val ⊆ carrierPoint Y →
      RegularLength μ.val → RegularLength (d.inclusion.toEmbedding μ.val) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  intro h μ closed low cap reg z hz g fn
  obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff z μ.val).mp hz
  have box : a ×ˢ μ.val ⊆ carrierPoint Y := by
    intro t ht
    obtain ⟨n,hn,b,hb,rfl⟩ := mem_prod_iff.mp ht
    have μh := h.ordinal.toIsTransitive.transitive _ low
    exact cap _ (pair_at_limit h closed (ordinal_subset_level h _ (μh _ (μ.ordinal.toIsTransitive.transitive _ ha _ hn)))
      (ordinal_subset_level h _ (μh _ hb)))
  have sub : g ⊆ f (a ×ˢ μ.val) := by rw [e.map_product]; exact subset_prod_of_mem_function fn
  have raw := (class_subset_iff g (f (carrierPoint Y))).mp (subset_trans sub (e.check_subset box))
  let v : A := ⟨g.val,d.subsets g.val raw g.property⟩
  have typed : v ∈ μ.val ^ a := (class_function_iff v a μ.val).mpr ((class_function_iff g (f a) (f μ.val)).mp fn)
  obtain ⟨b,hb,capB⟩ := reg a ha v typed
  exact ⟨f b,(e.mem_iff _ _).mpr hb,(class_subset_iff (range g) (f b)).mpr (by
    change (range g).val ⊆ b.val
    rw [class_range_val]
    exact class_range_val v ▸ (class_subset_iff (range v) b).mp capB)⟩

private def PrefixRanks (P : V) (h : Ordinal V) : Prop :=
  ∀ b ∈ h.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < h ∧ RankStatement.SuccClosed μ ∧ RegularLength μ.val ∧ P ∈ cumulativeLevel μ.val

private theorem orbit_prefix_ranks {critical s : V} {j : V → V} (h : Ordinal V) (elem : Elementary (· ∈ ·) j)
    (orbit : ClassOrbit h.val critical s j) {P : V} (small : P ∈ cumulativeLevel h.val) : PrefixRanks P h := by
  obtain ⟨t,th,sub⟩ := (mem_cumulativeLevel h).mp small
  let β := (h.ordinal.of_mem th).toOrdinal
  intro b bh
  let a := (h.ordinal.of_mem bh).toOrdinal
  obtain ⟨n,hn,hi⟩ := orbit.cofinal (max a β).val (show max a β < h from max_lt_iff.mpr ⟨bh,th⟩)
  have big := RankGround.orbit_inaccessible elem orbit n hn
  let μ := big.1.toOrdinal
  have cm : max a β < μ := hi
  have reg := inaccessible_regular μ big
  have closed := RankForcing.regular_length_succ_closed μ (big.1.toIsTransitive.transitive _ big.2.1 _ (by simp)) reg
  exact ⟨μ,lt_of_le_of_lt (le_max_left a β) cm,orbit.stages n hn,closed,reg,
    (mem_cumulativeLevel μ).mpr ⟨t,lt_of_le_of_lt (le_max_right a β) cm,sub⟩⟩

/-- At a bounded forcing stage, carrier choice in the constructible
prefix extension gives full choice at the same length in the outer
prefix extension. Both generics and their length are held fixed. -/
theorem DiagonalGround.prefix_history_choice :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ {j : A → A} (h γ : Ordinal A) {c s : A}, Elementary (· ∈ ·) j → ClassOrbit h.val c s j →
      RankStatement.SuccClosed h → carrierPoint Y = cumulativeLevel h.succ.val → γ < h →
      ∀ {P o one : A}, P ∈ cumulativeLevel h.val → ∀ (law : Iteration.OrderLaws P o one)
        (H : GroundGeneric (f P) (Refines (f o))),
        let G := e.restrictGeneric H
        let big := e.map_order_laws law
        letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
        letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
        let p := check law.2.1 G law.1 one
        let q := check big.2.1 H big.1 (f one)
        HistoryChoiceOn (p γ.val) (℘ (cumulativeLevel (p h.val))) → HistoryChoice (q (f γ.val)) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  dsimp only
  intro j h γ c s elem orbit closed rank short P o one small law H
  let C := carrierPoint Y
  let T := cumulativeLevel h.val
  have Cpow : C = ℘ T := rank.trans (level_succ h)
  have Tsub : T ⊆ C := fun x hx => (congrArg (fun a : A => x ∈ a) Cpow).mpr
    (mem_power_iff.mpr ((level_transitive h).transitive _ hx))
  let h' := (e.map_ordinal h.val h.ordinal).toOrdinal
  have level : f T = cumulativeLevel h'.val := d.level_eq h Tsub
  have topLevel : f C = cumulativeLevel h'.succ.val := by
    have cap : cumulativeLevel h.succ.val ⊆ C := fun x hx => (congrArg (fun z : A => x ∈ z) rank).mpr hx
    have eq := d.level_eq h.succ cap
    have idx : f h.succ.val = h'.succ.val := e.map_succ h.val
    exact (congrArg f rank).trans (eq.trans (congrArg cumulativeLevel idx))
  have supply := orbit_prefix_ranks h elem orbit small
  have outer : PrefixRanks (f P) h' := by
    intro b bh
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff b h.val).mp bh
    obtain ⟨μ,aμ,μh,μc,reg,smallP⟩ := supply a ha
    let t := (e.map_ordinal μ.val μ.ordinal).toOrdinal
    have μLevel := d.level_eq μ (subset_trans (cumulativeLevel_mono μh.le) Tsub)
    exact ⟨t,(e.mem_iff _ _).mpr aμ,(e.mem_iff _ _).mpr μh,map_closed e μ μc,d.regular_below h μ closed μh Tsub reg,
      μLevel ▸ (e.mem_iff _ _).mpr smallP⟩
  let G := e.restrictGeneric H
  let big := e.map_order_laws law
  letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let p := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
  let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let N := genericNameModel big.2.1 H big.1
  let δ := (p.map_ordinal h.val h.ordinal).toOrdinal
  let δ' := (q.map_ordinal h'.val h'.ordinal).toOrdinal
  let α := (p.map_ordinal γ.val γ.ordinal).toOrdinal
  let α' := (q.map_ordinal (f γ.val) (e.map_ordinal _ γ.ordinal)).toOrdinal
  have r := RankForcing.full_rank_pool law.2.1 G law.1 law.2.2.1 law.2.2.2 h supply
  have r' := RankForcing.full_rank_pool big.2.1 H big.1 big.2.2.1 big.2.2.2 h' outer
  have old : N.val (f (T ×ˢ P)) = cumulativeLevel δ'.val := by rw [e.map_product,level]; exact r'
  obtain ⟨L,checks,low,pow,pow₂⟩ := d.prefix_power_ranks h closed Cpow ((level_transitive h).transitive P small) law H
  have lift : L.toEmbedding (cumulativeLevel δ.val) = cumulativeLevel δ'.val := r ▸ low.trans old
  have liftP : L.toEmbedding (℘ (cumulativeLevel δ.val)) = ℘ (cumulativeLevel δ'.val) :=
    r ▸ pow.trans (congrArg (fun x => ℘ x) old)
  have liftP₂ : L.toEmbedding (℘ (℘ (cumulativeLevel δ.val))) = ℘ (L.toEmbedding (℘ (cumulativeLevel δ.val))) := by
    rw [liftP]
    exact r ▸ pow₂.trans (congrArg (fun x => ℘ (℘ x)) old)
  have agree (z : GenericExtension big.2.1 H big.1) (sub : z ⊆ L.toEmbedding (℘ (cumulativeLevel δ.val))) :=
    (L.mem_image_iff z (℘ (℘ (cumulativeLevel δ.val)))).mp (liftP₂.symm ▸ mem_power_iff.mpr sub)
  have μ := RankGround.omega_below_critical elem orbit.criticalOrdinal.toOrdinal orbit.rises orbit.fixed
  have natBelow : (ω : GenericExtension law.2.1 G law.1) ∈ δ.val :=
    p.map_omega ▸ (p.mem_iff _ _).mpr (h.ordinal.toIsTransitive.transitive _ orbit.below _ μ)
  have nat := subset_trans (δ.ordinal.toIsTransitive.transitive _ natBelow) (ordinal_subset_level δ)
  have limits := map_closed p h closed
  obtain ⟨sq,sf,onto⟩ := power_rank_square δ limits nat
  intro dc
  apply d.generic_choice_of_carrier h' topLevel big H α'
  apply L.carrier_history_choice_of_agreement δ α δ' α' (checks γ.val) limits (map_closed q h' (map_closed e h closed))
    (subset_trans (δ.ordinal.toIsTransitive.transitive _ ((p.mem_iff _ _).mpr short)) (ordinal_subset_level δ))
    lift liftP (fun z sub => by obtain ⟨x,_,eq⟩ := agree z sub; exact ⟨x,eq.symm⟩) sf onto dc

end PalomarI0469.SetForcing
