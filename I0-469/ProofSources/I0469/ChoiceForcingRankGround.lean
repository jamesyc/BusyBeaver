module
public import I0469.ChoiceForcingRankGroundElementary
public import I0469.ChoiceForcingReflectingCardinals

@[expose] public section
namespace PalomarI0469.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Identity (Formula Elementary)
open I0451.AssignmentCode (At Domain)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_mono domainMem RelativeConstructible)
open I0451.Logic.SetAssignments (CodedElementary)
open I0Witness RelativeHierarchy MembershipFormula
attribute [local instance] I0Witness.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In a rank which already satisfies ZF the ambient DC branch on X
belongs to the rank: it is a subset of the internal product ω × X. -/
theorem rank_dc (γ : Ordinal V) [Nonempty (Points γ)] [(Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (omegaIn : (ω : V) ∈ cumulativeLevel γ.val) (dc : InternalChoice.PointedDC V) : InternalChoice.PointedDC (Points γ) := by
  let P (x : V) := x ∈ cumulativeLevel γ.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (RankStage.level_transitive γ).transitive _ ha _ hb,
    by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γ))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  have ωEq := TransitiveClass.omega_val (P := P) omegaIn
  intro r X a bounds start serial
  have bounded : r.val ⊆ X.val ×ˢ X.val := by
    intro z hz
    let t : Points γ := ⟨z,(RankStage.level_transitive γ).transitive _ r.property _ hz⟩
    exact class_product_val (P := P) X X ▸ (show t.val ∈ (X ×ˢ X).val from bounds t hz)
  have total (x : V) (hx : x ∈ X.val) : ∃ y ∈ X.val, (⟨x,y⟩ₖ : V) ∈ r.val := by
    let t : Points γ := ⟨x,(RankStage.level_transitive γ).transitive _ X.property _ hx⟩
    obtain ⟨y,hy,hit⟩ := serial t hx
    exact ⟨y.val,hy,(class_entry_iff (P := P) r t y).mp hit⟩
  obtain ⟨c,fn,starts,steps⟩ := dc r.val X.val a.val bounded start total
  let product := (ω : Points γ) ×ˢ X
  have prodEq : product.val = (ω : V) ×ˢ X.val := (class_product_val (P := P) _ _).trans (congrArg (fun t : V => t ×ˢ X.val) ωEq)
  have inRank := subset_small γ product.property (prodEq.symm ▸ subset_prod_of_mem_function fn)
  let path : Points γ := ⟨c,inRank⟩
  refine ⟨path,(class_function_iff (P := P) path (ω : Points γ) X).mpr ((congrArg (fun t : V => c ∈ X.val ^ t) ωEq).mpr fn),
    (class_entry_iff (P := P) path 0 a).mpr ?_,fun n hn x y u v => (class_entry_iff (P := P) r x y).mpr ?_⟩
  · simpa only [zero_def,TransitiveClass.empty_val (P := P)] using starts
  · apply steps n.val (ωEq ▸ (show n.val ∈ (ω : Points γ).val from hn)) x.val y.val ((class_entry_iff (P := P) path n x).mp u)
    simpa only [TransitiveClass.succ_val (P := P)] using (class_entry_iff (P := P) path (succ n) y).mp v

private theorem inner_rank_agreement {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : Ordinal (ConstructiblePoint X)) (γ : Ordinal V) (same : (cumulativeLevel h.val).val = cumulativeLevel γ.val)
    [Nonempty (Points h)] [Nonempty (Points γ)] (σ : SetTheorySentence) :
    (Points h)↓[ℒₛₑₜ] ⊧ σ ↔ (Points γ)↓[ℒₛₑₜ] ⊧ σ := by
  let eqv : Points h ≃ Points γ :=
    { toFun := fun p => ⟨p.val.val,same ▸ (show p.val.val ∈ (cumulativeLevel h.val).val from p.property)⟩
      invFun := fun p =>
        let hm : p.val ∈ (cumulativeLevel h.val).val := same.symm ▸ p.property
        ⟨⟨p.val,class_mem (cumulativeLevel h.val).property hm⟩,hm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have agrees := Formula.eval_equiv eqv (fun a b : Points h => a ∈ b) (fun a b : Points γ => a ∈ b)
    (fun _ _ => Iff.rfl) (lower σ id Empty.elim) ![]
  have left := closed_eval (V := Points h) σ
  have right := closed_eval (V := Points γ) σ
  exact left.symm.trans (agrees.trans (by simpa only [Matrix.empty_eq] using right))

/-- The normalized rank witness supplies a ZF model at its actual
critical supremum, computed in the original ambient model. -/
theorem normalized_rank_zf (γ κ : Ordinal V) [Nonempty (Points γ)] (closed : RankStatement.SuccClosed γ) (below : κ < γ)
    {X code s : V} (carrier : X = cumulativeLevel γ.succ.val)
    (coded : CodedElementary (cumulativeLevel γ.succ.succ.val) code)
    (fix : ∀ i ∈ κ.val, At (fun a b : V => a ∈ b) code i i)
    (orbit : CriticalOrbit γ.val κ.val code s) (sIn : s ∈ X) (sup : ⋃ˢ range s = γ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At (fun a b : V => a ∈ b) code x.val y ↔ y = (j x).val) :
    (Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  have data := class_orbit_data γ κ closed below carrier coded fix orbit sIn sup elementary agrees
  let H := data.heightOrdinal.toOrdinal
  let K := data.criticalOrdinal.toOrdinal
  have inf : Ordinal.ω (V := ConstructiblePoint X) < K := omega_below_critical elementary K data.rises data.fixed
  let := rank_nonempty K inf
  let := rank_nonempty H (inf.trans data.below)
  have zf := limit_rank_zf elementary H K data.below data.fixed data.fixedHeight data.first data.shift data.stages data.cofinal data.rises
  have same : (cumulativeLevel H.val).val = cumulativeLevel γ.val :=
    TransitiveClass.cumulativeLevel_val γ.succ (by rw [← carrier]; exact base_in_class X) (class_ordinal X) γ γ.lt_succ.le
  exact ⟨fun σ ax => (inner_rank_agreement H γ same σ).mp (zf.models_set ax)⟩

/-- The same boundedness holds for every original ambient function
from V_β to κ. Its graph is a subset of V_γ, so the rank carrier
contains the graph even if it was specified outside L(V_(γ+1)). -/
theorem bounds_from_class (γ κ : Ordinal V) (closed : RankStatement.SuccClosed γ) (below : κ < γ)
    {X : V} (carrier : X = cumulativeLevel γ.succ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (bounds : let K := (⟨κ,class_ordinal X κ⟩ : ConstructiblePoint X)
      ∀ i ∈ K, ∀ f ∈ K ^ cumulativeLevel i, ∃ b ∈ K, range f ⊆ b)
    (β : Ordinal V) (small : β < κ) {g : V} (fn : g ∈ κ.val ^ cumulativeLevel β.val) :
    ∃ b ∈ κ.val, range g ⊆ b := by
  let Point := ConstructiblePoint X
  let K : Point := ⟨κ,class_ordinal X κ⟩
  let idx : Point := ⟨β,class_ordinal X β⟩
  let δ := ((class_ordinal_iff idx).mpr β.ordinal).toOrdinal
  have lo : idx ∈ K := small
  have stage : (cumulativeLevel idx).val = cumulativeLevel β.val :=
    TransitiveClass.cumulativeLevel_val γ.succ (by rw [← carrier]; exact base_in_class X) (class_ordinal X)
      β (le_of_lt (small.trans (below.trans γ.lt_succ)))
  have graphIn : g ∈ X := by
    rw [carrier,RankStage.level_succ,mem_power_iff]
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact pair_at_limit γ closed (cumulativeLevel_mono (le_of_lt (small.trans below)) x hx)
      (RankStage.ordinal_subset_level γ y (γ.ordinal.toIsTransitive.transitive _ below y hy))
  let f : Point := ⟨g,class_mem (base_in_class X) graphIn⟩
  have typed : f ∈ K ^ cumulativeLevel idx := (class_function_iff f _ _).mpr (by simpa only [stage] using fn)
  obtain ⟨b,hb,sub⟩ := bounds idx lo f typed
  refine ⟨b.val,hb,?_⟩
  exact class_range_val f ▸ (class_subset_iff (range f) b).mp sub

theorem normalized_critical_bounds (γ κ : Ordinal V) (closed : RankStatement.SuccClosed γ) (below : κ < γ)
    {X : V} (carrier : X = cumulativeLevel γ.succ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j) {s : ConstructiblePoint X}
    (data : ClassOrbit (⟨γ,class_ordinal X γ⟩ : ConstructiblePoint X) ⟨κ,class_ordinal X κ⟩ s j)
    (β : Ordinal V) (small : β < κ) {g : V} (fn : g ∈ κ.val ^ cumulativeLevel β.val) :
    ∃ b ∈ κ.val, range g ⊆ b :=
  bounds_from_class γ κ closed below carrier (fun i hi f fn =>
    critical_bounds_rank_maps elementary data.criticalOrdinal.toOrdinal data.rises data.fixed
      (data.criticalOrdinal.of_mem hi).toOrdinal hi fn) β small fn

end PalomarI0469.RankGround
