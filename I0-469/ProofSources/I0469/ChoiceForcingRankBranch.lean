module
public import I0469.ChoiceForcingLocalBranch
public import I0469.ChoiceForcingReflectingCardinals

public section
namespace PalomarI0469.SetForcing.RankForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (cumulativeLevel mem_cumulativeLevel cumulativeLevel_mono)
open I0Witness RankStage RankStatement RelativeHierarchy OrdinalChoice SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem pool_bound (height : Ordinal V) (cl : SuccClosed height) {x : V} (hx : x ∈ cumulativeLevel height.val) :
    ∃ α : Ordinal V, α < height ∧ x ∈ cumulativeLevel α.val := by
  obtain ⟨a,ha,sub⟩ := (mem_cumulativeLevel height).mp hx
  let α := (height.ordinal.of_mem ha).toOrdinal
  exact ⟨α.succ,cl _ ha,(congrArg (fun D : V => x ∈ D) (level_succ α)).mpr (mem_power_iff.mpr sub)⟩

private theorem levy_and_order_in_rank (height γ δ : Ordinal V) (cl : SuccClosed height) (gδ : γ < δ) (belowHeight : δ < height) :
    let P := levy γ.val (cumulativeLevel δ.val)
    P ∈ cumulativeLevel height.val ∧ extensionOrder P ∈ cumulativeLevel height.val := by
  let X := cumulativeLevel δ.val
  have xi : X ∈ cumulativeLevel height.val := level_in_level height belowHeight
  have gi := ordinal_subset_level height _ (lt_trans gδ belowHeight)
  have env := product_in_limit height cl (product_in_limit height cl gi xi) xi
  obtain ⟨a,ha,sub⟩ := (mem_cumulativeLevel height).mp env
  let α := (height.ordinal.of_mem ha).toOrdinal
  have all {p : V} (hp : p ∈ levy γ.val X) : p ∈ cumulativeLevel α.succ.val := by
    rw [level_succ,mem_power_iff]
    intro z hz
    obtain ⟨k,hk,y,hy,rfl⟩ := mem_prod_iff.mp ((mem_levy.mp hp).1 z hz)
    obtain ⟨u,hu,yu⟩ := mem_sUnion_iff.mp hy
    exact sub _ (mem_prod_iff.mpr ⟨k,hk,y,(level_transitive δ).transitive u hu y yu,rfl⟩)
  have pIn : levy γ.val X ∈ cumulativeLevel height.val := (mem_cumulativeLevel height).mpr ⟨α.succ.val,cl _ ha,fun _ h => all h⟩
  obtain ⟨c,hc,outer⟩ := (mem_cumulativeLevel height).mp (product_in_limit height cl pIn pIn)
  exact ⟨pIn,(mem_cumulativeLevel height).mpr ⟨c,hc,subset_trans (extensionOrder_subset _) outer⟩⟩

/-- All Levy names in Vλ are covered by choosing two sufficiently
large successor-closed stages below λ. -/
theorem rank_levy_branch (height γ δ : Ordinal V) (lc : SuccClosed height)
    (cofinal : ∀ α : Ordinal V, α < height → ∃ τ : Ordinal V, α < τ ∧ τ < height ∧ SuccClosed τ)
    (gδ : γ < δ) (belowHeight : δ < height) (reflects : ReflectsRanks height.val δ.val)
    (cl : SuccClosed γ) (regular : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val)
    {P : V} (shape : P = levy γ.val (cumulativeLevel δ.val)) (G : GroundGeneric P (Refines (extensionOrder P)))
    (top : (∅ : V) ∈ P) (greatest : ∀ p ∈ P, Refines (extensionOrder P) p ∅)
    {a r : V} (ha : a ∈ cumulativeLevel height.val) (hr : r ∈ cumulativeLevel height.val) :
    let tr := extensionOrder_trans P
    let re := extensionOrder_refl P
    letI := generic_extension_zf tr G re top greatest
    let N := genericNameModel tr G re
    let κ := check tr G re ∅ γ.val
    IsNonempty (N.val a) →
      (∀ i ∈ κ, ∀ f ∈ (N.val a) ^ i, ∃ y ∈ N.val a, I0451.AssignmentCode.At (· ∈ ·) (N.val r) f y) →
        ∃ s ∈ (N.val a) ^ κ, ∀ i ∈ κ, ∀ y, I0451.AssignmentCode.At (· ∈ ·) s i y →
          I0451.AssignmentCode.At (· ∈ ·) (N.val r) (s ↾ i) y := by
  subst P
  let P := levy γ.val (cumulativeLevel δ.val)
  obtain ⟨hp,ho⟩ := levy_and_order_in_rank height γ δ lc gδ belowHeight
  obtain ⟨ap,al,ai⟩ := pool_bound height lc ha
  obtain ⟨rp,rl,ri⟩ := pool_bound height lc hr
  obtain ⟨pp,pl,pi⟩ := pool_bound height lc hp
  obtain ⟨op,ol,oi⟩ := pool_bound height lc ho
  let bound := max (max ap rp) (max pp δ)
  obtain ⟨τ,bt,tl,tc⟩ := cofinal bound (max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨al,rl⟩,max_lt_iff.mpr ⟨pl,belowHeight⟩⟩)
  obtain ⟨θ,above,hl,hc⟩ := cofinal (max op τ) (max_lt_iff.mpr ⟨ol,tl⟩)
  have th : τ < θ := lt_of_le_of_lt (le_max_right op τ) above
  have od : op < θ := lt_of_le_of_lt (le_max_left op τ) above
  have within : ap < τ ∧ rp < τ ∧ pp < τ ∧ δ < τ := by
    simpa only [bound,max_lt_iff,and_assoc] using bt
  obtain ⟨at₀,rt,pt,dt⟩ := within
  have pin := cumulativeLevel_mono pt.le _ pi
  let D : Stage V := ⟨θ,hc,⟨cumulativeLevel τ.val,level_in_level θ th⟩,
    ⟨P,cumulativeLevel_mono th.le _ pin⟩,⟨extensionOrder P,cumulativeLevel_mono od.le _ oi⟩,
    level_transitive τ,extensionOrder_trans P,G,extensionOrder_refl P⟩
  exact local_levy_branch D γ δ τ rfl rfl rfl (lt_trans gδ dt) tc th pin
    (reflects _ gδ _ hl (lt_trans dt th)) cl regular naturals dc top greatest
    ⟨a,cumulativeLevel_mono at₀.le _ ai⟩ ⟨r,cumulativeLevel_mono rt.le _ ri⟩

end PalomarI0469.SetForcing.RankForcing
