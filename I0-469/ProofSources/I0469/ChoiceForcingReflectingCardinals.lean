module
public import I0469.ChoiceForcingRankCapture
public import I0469.ChoiceForcingCritical

public section
namespace PalomarI0469.I0Witness
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Identity (Elementary)
open I0451.Logic.ZFModel (RelativeConstructible cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_mono)
open I0451.Logic.SetAssignments (CodedElementary restrictedGraph restrictedGraph_at at_iff_mem_kpair)
open RankStage RankStatement RelativeHierarchy SetTheoryClosure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every target rank above δ and below λ reflects each of its
parameters to a source below δ, above a prescribed cutoff. -/
@[expose] def ReflectsRanks (height δ : V) : Prop :=
  ∀ cut ∈ δ, ∀ t ∈ height, δ ∈ t → ∀ a ∈ cumulativeLevel t, CapturesRank cut δ t a

def reflectsRanksDef : SetTheorySemisentence 2 :=
  “h δ. ∀ cut ∈ δ, ∀ t ∈ h, δ ∈ t → ∃ T, !cumulativeLevelDef T t ∧ ∀ a ∈ T, !capturesRankDef cut δ t a”

theorem reflectsRanks_defines : ℒₛₑₜ-relation[V] ReflectsRanks via reflectsRanksDef :=
  .mk fun v => by simp [reflectsRanksDef,ReflectsRanks,cumulativeLevel_defines.iff,capturesRank_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem cofinal_reflection (γ κ : Ordinal V) {W g s : V} (rank : W = cumulativeLevel γ.val)
    (below : κ < γ) (gf : g ∈ W ^ W) (coded : I0451.Logic.SetAssignments.PreservesSatisfaction W W g)
    {j : V → V} (elementary : Elementary (· ∈ ·) j) (rep : ∀ x ∈ W, value g x = j x)
    (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) (fixedHeight : j γ.val = γ.val)
    (first : znth s (0 : V) = κ.val) (orbit : ∀ n ∈ (ω : V), j (znth s n) = znth s (SetTheory.succ n))
    (cofinal : ∀ b ∈ γ.val, ∃ n ∈ (ω : V), b ∈ znth s n) :
    ∀ n ∈ (ω : V), ReflectsRanks γ.val (znth s n) := by
  have descr := (reflectsRanks_defines (V := V)).to_definable
  apply naturalNumber_induction (fun n => ReflectsRanks γ.val (znth s n)) (by definability)
  · rw [first]
    intro cut hk t ht kt a ha
    exact rank_capture_of_critical_orbit γ κ rank below gf coded elementary rep fixed first orbit cofinal hk
      (γ.ordinal.of_mem ht).toOrdinal kt ht ha
  · intro n hn ih
    have next : ReflectsRanks (j γ.val) (j (znth s n)) :=
      (SetTheoryMap.relation elementary reflectsRanks_defines ![γ.val,znth s n]).mp ih
    rwa [fixedHeight,orbit n hn] at next

/-- Internal facts about the same critical sequence and elementary map
inside the constructible ground. -/
structure ClassOrbit (height critical sequence : V) (j : V → V) : Prop where
  heightOrdinal : IsOrdinal height
  criticalOrdinal : IsOrdinal critical
  below : critical ∈ height
  rises : critical ∈ j critical
  lowerGraph : ∃ g ∈ (cumulativeLevel height) ^ (cumulativeLevel height),
    I0451.Logic.SetAssignments.PreservesSatisfaction (cumulativeLevel height) (cumulativeLevel height) g ∧
    ∀ x ∈ cumulativeLevel height, value g x = j x
  fixed : ∀ x ∈ cumulativeLevel critical, j x = x
  fixedHeight : j height = height
  first : znth sequence 0 = critical
  shift : ∀ n ∈ (ω : V), j (znth sequence n) = znth sequence (succ n)
  stages : ∀ n ∈ (ω : V), znth sequence n ∈ height
  cofinal : ∀ b ∈ height, ∃ n ∈ (ω : V), b ∈ znth sequence n

theorem class_orbit_data (γ κ : Ordinal V) (closed : SuccClosed γ) (below : κ < γ)
    {X code s : V} (carrier : X = cumulativeLevel (γ.succ : V))
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (fixed : ∀ i ∈ κ.val, At (fun a b : V => a ∈ b) code i i)
    (orbit : CriticalOrbit γ.val κ.val code s) (sIn : s ∈ X) (sup : ⋃ˢ range s = γ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At (fun a b : V => a ∈ b) code x.val y ↔ y = (j x).val) :
    let height : ConstructiblePoint X := ⟨γ,class_ordinal X γ⟩
    let critical : ConstructiblePoint X := ⟨κ,class_ordinal X κ⟩
    let sequence : ConstructiblePoint X := ⟨s,class_mem (base_in_class X) sIn⟩
    ClassOrbit height critical sequence j := by
  let Point := ConstructiblePoint X
  let C := carrierPoint X
  let W := cumulativeLevel γ.val
  let h : Point := ⟨γ,class_ordinal X γ⟩
  let k : Point := ⟨κ,class_ordinal X κ⟩
  let H := ((class_ordinal_iff h).mpr γ.ordinal).toOrdinal
  let K := ((class_ordinal_iff k).mpr κ.ordinal).toOrdinal
  let lower : Point := ⟨W,class_mem C.property (show W ∈ X from carrier.symm ▸ level_in_level γ.succ γ.lt_succ)⟩
  have ranks (a : Ordinal V) (le : a ≤ γ.succ) : (cumulativeLevel (⟨a,class_ordinal X a⟩ : Point)).val = cumulativeLevel a.val :=
    TransitiveClass.cumulativeLevel_val γ.succ (by rw [← carrier]; exact base_in_class X) (class_ordinal X) a le
  have lv : lower = cumulativeLevel h := Subtype.ext (ranks γ (le_of_lt γ.lt_succ)).symm
  have widen : W ⊆ X := by rw [carrier]; exact cumulativeLevel_mono (le_of_lt γ.lt_succ)
  obtain ⟨basic,seedIn⟩ := derived_seed γ closed coded
  let seed := restrictedGraph code W
  have seedX : seed ∈ X := by rw [carrier]; exact seedIn
  let g : Point := ⟨seed,class_mem C.property seedX⟩
  have rawFn := restricted_function basic
  rw [restrict_graph_idempotent] at rawFn
  have fn : g ∈ lower ^ lower := (class_function_iff g lower lower).mpr rawFn
  have cc : CodedElementary lower g := class_codedElementary_of_ambient basic
  have rep (x : Point) (hx : x ∈ lower) : value g x = j x := by
    have edge := (class_at_iff g x (value g x)).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hx))
    have raw := ((restrictedGraph_at code W _ _).mp edge).2.2
    exact Subtype.ext ((agrees x (widen _ hx) _).mp raw)
  have fixes (x : Point) (hx : x ∈ cumulativeLevel k) : j x = x := by
    have kRank := ranks κ (le_trans (le_of_lt below) (le_of_lt γ.lt_succ))
    have raw : x.val ∈ cumulativeLevel κ.val := kRank ▸ (show x.val ∈ (cumulativeLevel k).val from hx)
    have fixedHere := rank_graph_fixes_below γ closed coded κ (le_of_lt below) fixed x.val raw
    exact Subtype.ext ((agrees x (widen _ (cumulativeLevel_mono (le_of_lt below) _ raw)) _).mp fixedHere).symm
  have fixH : j h = h := by
    obtain ⟨inside,hit⟩ := rank_graph_fixes_height γ coded
    exact Subtype.ext ((agrees h (carrier.symm ▸ inside) _).mp hit).symm
  let seq : Point := ⟨s,class_mem C.property sIn⟩
  have first : znth seq (0 : Point) = k := by
    apply Subtype.ext
    rw [class_znth_val seq (0 : Point),show (0 : Point).val = (0 : V) from class_empty_val]
    exact orbit.starts
  have modelSeq : Seq s := ⟨IsFunction.of_mem orbit.indexed,ω,domain_eq_of_mem_function orbit.indexed,inferInstance⟩
  have len := modelSeq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)
  have shift (n : Point) (hn : n ∈ (ω : Point)) : j (znth seq n) = znth seq (SetTheory.succ n) := by
    have ni : n.val ∈ (ω : V) := (class_omega_val (X := X)) ▸ (show n.val ∈ (ω : Point).val from hn)
    have inHeight := (mem_of_mem_functions orbit.indexed (modelSeq.znth (len.symm ▸ ni))).2
    have raw : (znth seq n).val ∈ X := (class_znth_val seq n).symm ▸ widen _ (ordinal_subset_level γ _ inHeight)
    apply Subtype.ext
    have hit := (agrees (znth seq n) raw _).mp ((class_znth_val seq n).symm ▸ orbit.follows n.val ni)
    rw [class_znth_val seq (SetTheory.succ n),class_succ_val]
    exact hit.symm
  have cofinal (b : Point) (hb : b ∈ h) : ∃ n ∈ (ω : Point), b ∈ znth seq n := by
    obtain ⟨a,ha,ba⟩ := mem_sUnion_iff.mp (sup.symm ▸ (show b.val ∈ γ.val from hb))
    obtain ⟨i,entry⟩ := mem_range_iff.mp ha
    have hi := (mem_of_mem_functions orbit.indexed entry).1
    have ni : i ∈ (ω : Point).val := (class_omega_val (X := X)).symm ▸ hi
    let n : Point := ⟨i,class_mem (ω : Point).property ni⟩
    refine ⟨n,ni,?_⟩
    change b.val ∈ (znth seq n).val
    rw [class_znth_val,show znth seq.val n.val = a from modelSeq.znth_eq_of_mem entry]
    exact ba
  have stages (n : Point) (hn : n ∈ (ω : Point)) : znth seq n ∈ h := by
    have ni : n.val ∈ (ω : V) := class_omega_val (X := X) ▸ (show n.val ∈ (ω : Point).val from hn)
    change (znth seq n).val ∈ γ.val
    rw [class_znth_val]
    exact (mem_of_mem_functions orbit.indexed (modelSeq.znth (len.symm ▸ ni))).2
  have rise : k ∈ j k := by
    rw [← first,shift _ zero_mem_ω]
    change (znth seq (0 : Point)).val ∈ (znth seq (SetTheory.succ (0 : Point))).val
    rw [class_znth_val,class_znth_val,class_succ_val,show (0 : Point).val = (0 : V) from class_empty_val]
    exact orbit.increasing 0 zero_mem_ω
  exact ⟨H.ordinal,K.ordinal,below,rise,⟨g,lv ▸ fn,lv ▸ cc.2,lv ▸ rep⟩,fixes,fixH,first,shift,stages,cofinal⟩

/-- Run the reflection argument inside the proper constructible model.
The rank graph supplies its actual set-sized lower map, and the critical
supremum provides cofinally many reflecting points in that model. -/
theorem reflecting_orbit_in_class (γ κ : Ordinal V) (closed : SuccClosed γ) (below : κ < γ)
    {X code s : V} (carrier : X = cumulativeLevel (γ.succ : V))
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (fixed : ∀ i ∈ κ.val, At (fun a b : V => a ∈ b) code i i)
    (orbit : CriticalOrbit γ.val κ.val code s) (sIn : s ∈ X) (sup : ⋃ˢ range s = γ.val)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At (fun a b : V => a ∈ b) code x.val y ↔ y = (j x).val) :
    let height : ConstructiblePoint X := ⟨γ,class_ordinal X γ⟩
    let sequence : ConstructiblePoint X := ⟨s,class_mem (base_in_class X) sIn⟩
    ∀ n ∈ (ω : ConstructiblePoint X), ReflectsRanks height (znth sequence n) := by
  let data := class_orbit_data γ κ closed below carrier coded fixed orbit sIn sup elementary agrees
  obtain ⟨g,fn,pres,rep⟩ := data.lowerGraph
  exact cofinal_reflection data.heightOrdinal.toOrdinal data.criticalOrdinal.toOrdinal rfl data.below fn pres
    elementary rep data.fixed data.fixedHeight data.first data.shift data.cofinal

end PalomarI0469.I0Witness
