module
public import I0469.I0TailCollapse
public import I0469.I0LimitDescent

public section
namespace PalomarI0469.I0Witness
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open RelativeHierarchy
open ZF207.OmegaInterpretation (add add_zero add_mem_omega)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The common image of an ordinal under all sufficiently late limit maps. -/
@[expose] def OrdinalStarAt (X h a y : V) : Prop :=
  IsOrdinal a ∧ ∃ c ∈ (ω : V), ∀ m ∈ (ω : V), c ⊆ m → LimitValueAt X h m a y

/-- Compute the ordinal star in the constructible model by collapsing a
trace whose entries are eventually the specified ordinal. -/
@[expose] def InnerOrdinalStar (C seed a y : V) : Prop :=
  IsOrdinal a ∧ ∃ c t, InnerHullTrace C seed c t ∧
    TailValueCompare (fun v _ => v = a) t t ∧ InnerLimitValue C seed c y

def innerOrdinalStarDef : SetTheorySemisentence 4 :=
  “C seed a y. !IsOrdinal.dfn a ∧ ∃ c t, !innerHullTraceDef C seed c t ∧
    (∃ N k, !isω N ∧ k ∈ N ∧ ∀ i ∈ N, !isSubsetOf k i → !znth.dfn a t i) ∧ !innerLimitValueDef C seed c y”

theorem innerOrdinalStar_defines : ℒₛₑₜ-relation₄[V] InnerOrdinalStar via innerOrdinalStarDef :=
  .mk fun v => by simp [innerOrdinalStarDef,InnerOrdinalStar,TailValueCompare,IsOrdinal.defined.iff,
    innerHullTrace_defines.iff,innerLimitValue_defines.iff,ω.defined.iff,Subset.defined_isSubsetOf.iff,
    znth.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

private theorem star_unique {a x y : V} (left : OrdinalStarAt X history a x) (right : OrdinalStarAt X history a y) : x = y := by
  obtain ⟨ord,i,hi,l⟩ := left
  obtain ⟨_,k,hk,r⟩ := right
  obtain ⟨m,hm,im,km⟩ := common_time hi hk
  obtain ⟨j,reads,_⟩ := w.first_limit_elementary closed clock pairs onto each hm
  let b : ConstructiblePoint X := ⟨a,class_ordinal X ord.toOrdinal⟩
  exact ((reads b _).mp (l m hm im)).trans ((reads b _).mp (r m hm km)).symm

/-- Once the iteration fixes an ordinal, every later leg has the same value. -/
theorem Witness.ordinal_star_of_fixed {i a y : V} (hi : i ∈ (ω : V)) (ord : IsOrdinal a)
    (fixed : ∀ m ∈ (ω : V), i ⊆ m → MapAt X (kpair.π₁ (znth history m)) a a)
    (atI : LimitValueAt X history i a y) : OrdinalStarAt X history a y := by
  exact ⟨ord,i,hi,w.limit_value_along closed clock pairs onto each hi (fun _ => a) (DefinableFunction.const a)
    (fun _ _ _ => class_ordinal X ord.toOrdinal) fixed atI⟩

theorem Witness.ordinal_star_exists_unique (start : znth history 0 = (⟨U,graph⟩ₖ : V)) (α : Ordinal V) :
    ∃! y, OrdinalStarAt X history α.val y := by
  obtain ⟨n,hn,fixes⟩ := w.iteration_ordinals_eventually_fixed closed clock pairs onto start each α
  have hi := ω_succ_closed hn
  obtain ⟨j,read,_⟩ := w.first_limit_elementary closed clock pairs onto each hi
  let a : ConstructiblePoint X := ⟨α,class_ordinal X α⟩
  have star := w.ordinal_star_of_fixed closed clock pairs onto each hi α.ordinal
    (fun m hm le => fixes m hm (le n (mem_succ_self n))) ((read a _).mpr rfl)
  exact ⟨_,star,fun _ other => star_unique w closed clock pairs onto each other star⟩

theorem Witness.ordinal_star_tail (start : znth history 0 = (⟨U,graph⟩ₖ : V)) {n a y : V} (hn : n ∈ (ω : V)) :
    OrdinalStarAt X (finiteTail history n) a y ↔ OrdinalStarAt X history a y := by
  have restrict {z : V} (s : OrdinalStarAt X history a z) : OrdinalStarAt X (finiteTail history n) a z := by
    obtain ⟨ord,c,hc,stable⟩ := s
    refine ⟨ord,c,hc,fun i hi late => (w.finite_tail_limit_value closed clock pairs onto each hn hi).mpr ?_⟩
    exact stable _ (add_mem_omega n i hn hi) (subset_trans late (time_le_add i n hi hn))
  refine ⟨fun s => ?_,restrict⟩
  obtain ⟨z,actual,_⟩ := w.ordinal_star_exists_unique closed clock pairs onto each start s.1.toOrdinal
  exact (star_unique w closed clock pairs onto (finiteTail_steps hn each) (restrict actual) s) ▸ actual

/-- The one seed formula defines the ambient ordinal star over L(X). -/
theorem Witness.inner_ordinal_star_iff (start : znth history 0 = (⟨U,graph⟩ₖ : V)) (a y : ConstructiblePoint X) :
    letI := class_zf X
    InnerOrdinalStar (carrierPoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) a y ↔
      OrdinalStarAt X history a.val y.val := by
  letI := class_zf X
  let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
  let states := fun i hi => (each i hi).1
  have absolute (t : ConstructiblePoint X) := tailValueCompare_iff_ambient
    (R := fun u _ : ConstructiblePoint X => u = a) (E := fun u _ : V => u = a.val)
    (fun u _ => Subtype.ext_iff) t t
  constructor
  · rintro ⟨ord,c,t,tr,stable,value⟩
    obtain ⟨p,_,cut,hcut,later⟩ := w.inner_trace_represents closed clock pairs onto start each c t tr
    have rep := (traceCorresponds_iff seed c p).mpr ⟨t,tr,cut,hcut,later⟩
    have py := (w.inner_value_iff closed clock pairs onto start each c y rep).mp value
    obtain ⟨d,hd,constant⟩ := (absolute t).mp stable
    obtain ⟨m,hm,cm,dm⟩ := common_time hcut hd
    exact ⟨(class_ordinal_iff a).mp ord,m,hm,fun i hi le =>
      ⟨p,constant i hi (subset_trans dm le) ▸ later i hi (subset_trans cm le),py⟩⟩
  · rintro ⟨ord,k,hk,stable⟩
    obtain ⟨p,_,py⟩ := stable k hk (subset_refl _)
    obtain ⟨c,t,tr,cut,hcut,later⟩ := w.inner_trace_onto closed clock pairs onto start each py.node
    have rep := (traceCorresponds_iff seed c p).mpr ⟨t,tr,cut,hcut,later⟩
    refine ⟨(class_ordinal_iff a).mpr ord,c,t,tr,(absolute t).mpr ?_,
      (w.inner_value_iff closed clock pairs onto start each c y rep).mpr py⟩
    obtain ⟨m,hm,km,cm⟩ := common_time hk hcut
    refine ⟨m,hm,fun i hi le => ?_⟩
    have left := later i hi (subset_trans cm le)
    obtain ⟨q,right,qy⟩ := stable i hi (subset_trans km le)
    have pq := (w.ambient_collapseAt_reflects closed clock pairs onto states
      (w.ambient_limit_wellFounded closed clock pairs onto each) py qy).1.mpr rfl
    subst q
    have inside := left.2.nodes.1.2.2
    rw [kpair.π₂_kpair] at inside
    exact (w.ambient_compare_at_same_time closed clock pairs onto states hi inside a.property).1.mp
      (w.ambient_agrees_trans closed clock pairs onto states left.2 (ambient_agrees_symm right.2))

theorem Witness.ordinal_star_is_ordinal {a y : V} (star : OrdinalStarAt X history a y) : IsOrdinal y := by
  obtain ⟨ord,c,hc,later⟩ := star
  obtain ⟨j,graph,elementary⟩ := w.first_limit_elementary closed clock pairs onto each hc
  let b : ConstructiblePoint X := ⟨a,class_ordinal X ord.toOrdinal⟩
  have before := (ordinal_formula_eval (fun _ ha _ hb => class_mem ha hb) b).mpr ord
  have after : ordinalFormula.eval (· ∈ ·) ![j b] := by
    simpa only [Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const] using
      (elementary ordinalFormula ![b]).mp before
  rw [(graph b y).mp (later c hc (subset_refl _))]
  exact (ordinal_formula_eval (fun _ ha _ hb => TransitiveClass.mem ha hb) (j b)).mp after

/-- The same definition works from the proper lower graph at any
internally finite origin. -/
theorem Witness.inner_ordinal_star_from_finite_seed (start : znth history 0 = (⟨U,graph⟩ₖ : V))
    {n : V} (hn : n ∈ (ω : V)) (a y : ConstructiblePoint X) :
    letI := class_zf X
    ∃ seed : ConstructiblePoint X, seed.val = kpair.π₂ (znth history n) ∧
      (InnerOrdinalStar (carrierPoint X) seed a y ↔ OrdinalStarAt X history a.val y.val) := by
  letI := class_zf X
  obtain ⟨shape,_,state⟩ := (each n hn).1
  have origin : znth (finiteTail history n) 0 =
      (⟨kpair.π₁ (znth history n), kpair.π₂ (znth history n)⟩ₖ : V) := by
    rw [finiteTail_at _ _ zero_mem_ω,ZF207.OmegaInterpretation.add_zero]
    exact shape
  exact ⟨⟨_,state.proper⟩,rfl,(state.inner_ordinal_star_iff closed clock pairs onto (finiteTail_steps hn each)
    origin a y).trans (w.ordinal_star_tail closed clock pairs onto each start hn)⟩

end PalomarI0469.I0Witness
