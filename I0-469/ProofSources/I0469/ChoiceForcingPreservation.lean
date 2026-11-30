module
public import I0469.ChoiceForcingUltrapower
public import I0469.RankCriticalPoint
public import I0469.ClassRankAbsoluteness

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (at_defines at_iff_mem_kpair)
open I0451.Logic.ZFModel (RelativeConstructible relativeConstructible_defines relativeConstructibleStage cumulativeLevel)
open RelativeHierarchy I0Theory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [TransitiveClass.ContainsOmega P]
local notation "Point" => Subtype P
local notation "E" => (fun x y => x ∈ y)

private theorem map_reads {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X U x y : M) :
    MapAt X U x y ↔ RelativeConstructible X x ∧ ∃ f : M, Admissible X f ∧
      (∀ t ∈ X, At E f t x) ∧ ValueAt X U f y := by
  simp [MapAt,ultrapowerEmbeddingDef,Admissible,ValueAt,at_defines.iff,relativeConstructible_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- Ground and extension compute the same proper map, including its
outputs. Existence in the inner model and uniqueness in the ambient
ultrapower identify the collapse of each constant representative. -/
theorem map_iff_inner (X U x : Point) (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P (α : V)) (filter : UltrafilterOn X U) (collapse : realizesUltrapowerDef.Evalb ![X,U])
    (y : V) : MapAt X.val U.val x.val y ↔ ∃ z : Point, z.val = y ∧ MapAt X U x z := by
  letI := class_zf X.val
  have known {f : V} (h : RelativeConstructible X.val f) : P f :=
    TransitiveClass.class_contains_constructible X transitive ords (definableSubsets_val (P := P)) h
  have absolute := TransitiveClass.constructible_iff X transitive ords (definableSubsets_val (P := P))
  have ambient := ultrafilter_ascent X U transitive ords filter
  constructor
  · intro hit
    obtain ⟨built,f,ad,constant,fy⟩ := (map_reads _ _ _ _).mp hit
    obtain ⟨rep,rf⟩ := (representative_eval X.val f).mp ad
    let u : Point := ⟨f,known (rf ▸ rep.graph.property)⟩
    have uf := (class_admissible_iff X u transitive ords).mpr ad
    obtain ⟨z,⟨_,atZ⟩,_⟩ := ((realizes_ultrapower_eval X U).mp collapse).1 u uf
    exact ⟨z,ultrapower_value_unique ambient (class_value_sound X U u z transitive ords atZ) fy,
      (map_reads _ _ _ _).mpr ⟨(absolute x).mpr built,u,uf,
        fun t ht => (class_at_iff u t x).mpr (constant t.val ht),atZ⟩⟩
  · rintro ⟨z,rfl,hit⟩
    obtain ⟨built,f,ad,constant,fy⟩ := (map_reads _ _ _ _).mp hit
    refine (map_reads _ _ _ _).mpr ⟨(absolute x).mp built,f.val,(class_admissible_iff X f transitive ords).mp ad,
      fun t ht => ?_,class_value_sound X U f z transitive ords fy⟩
    let t' : Point := ⟨t,TransitiveClass.mem X.property ht⟩
    exact (class_at_iff f t' x).mp (constant t' ht)

private theorem restrict_ascent {X U d e g : Point} (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P (α : V)) (filter : UltrafilterOn X U) (collapse : realizesUltrapowerDef.Evalb ![X,U])
    (restricts : Restricts X U d e g) : Restricts X.val U.val d.val e.val g.val := by
  have fn := (class_function_iff g d e).mp restricts.1
  refine ⟨fn,fun x hx y => ?_⟩
  let a : Point := ⟨x,TransitiveClass.mem d.property hx⟩
  rw [map_iff_inner X U a transitive ords filter collapse]
  constructor
  · intro hit
    have hy := (mem_of_mem_functions fn ((at_iff_mem_kpair _ _ _).mp hit)).2
    let b : Point := ⟨y,TransitiveClass.mem e.property hy⟩
    exact ⟨b,rfl,(restricts.2 a hx b).mp ((class_at_iff g a b).mpr hit)⟩
  · rintro ⟨b,rfl,hit⟩
    exact (class_at_iff g a b).mp ((restricts.2 a hx b).mpr hit)

/-- If a forcing extension preserves the lower rank and its successor
at the old witness, the same parameters witness the exact proper I₀
axiom there. The inner ZF model is transitive and contains all ordinals. -/
theorem Witness.ascends_at_limit {height κ W X U graph : Point} (w : Witness height κ W X U graph)
    (γ : Ordinal V) (limit : RankStatement.SuccClosed γ) (oldHeight : height.val = (γ : V))
    (lower : W.val = cumulativeLevel (γ : V)) (carrier : X.val = cumulativeLevel (γ.succ : V))
    (ords : ∀ α : Ordinal V, P (α : V)) : Witness height.val κ.val W.val X.val U.val graph.val := by
  have transitive : IsTransitive X.val := carrier.symm ▸ RankStage.level_transitive γ.succ
  have filter := (ultrafilter_eval X U).mp w.ultrafilter
  have map (a b : Point) : MapAt X.val U.val a.val b.val ↔ MapAt X U a b := by
    rw [map_iff_inner X U a transitive ords filter w.collapse]
    exact ⟨fun ⟨z,eq,hit⟩ => (Subtype.ext eq : z = b) ▸ hit,fun hit => ⟨b,rfl,hit⟩⟩
  have stages (a : Point) (ha : IsOrdinal a.val) :
      (relativeConstructibleStage X a).val = relativeConstructibleStage X.val a.val :=
    TransitiveClass.stage_val X transitive ords (definableSubsets_val (P := P)) ha.toOrdinal
  refine ⟨oldHeight.symm ▸ even_of_succ_closed γ limit,(TransitiveClass.ordinal_iff κ).mp w.criticalOrdinal,w.below,
    oldHeight.symm ▸ lower,oldHeight.symm ▸ carrier,(ultrafilter_eval _ _).mpr (ultrafilter_ascent X U transitive ords filter),
    collapse_ascent X U transitive ords filter w.collapse,(map X X).mpr w.fixesCarrier,(map height height).mpr w.fixesHeight,
    fun hit => w.movesCritical ((map κ κ).mp hit),fun i hi => ?_,restrict_ascent transitive ords filter w.collapse w.restriction,
    (TransitiveClass.constructible_iff X transitive ords (definableSubsets_val (P := P)) graph).mp w.proper,(stage_graphs _ _).mpr ?_⟩
  · let a : Point := ⟨i,TransitiveClass.mem κ.property hi⟩
    exact (map a a).mpr (w.fixesBelow a hi)
  · intro a ha
    let t : Point := ⟨a,ords ha.toOrdinal⟩
    obtain ⟨b,g,hb,image,stage,rest,pres⟩ := (stage_graphs X U).mp w.stages t ((TransitiveClass.ordinal_iff t).mpr ha)
    have ambientOrd := (TransitiveClass.ordinal_iff b).mp hb
    refine ⟨b.val,g.val,ambientOrd,(map t b).mpr image,?_,?_,?_⟩
    · simpa only [stages t ha,stages b ambientOrd] using (map _ _).mpr stage
    · simpa only [stages t ha,stages b ambientOrd] using restrict_ascent transitive ords filter w.collapse rest
    · simpa only [stages t ha,stages b ambientOrd] using (class_preservesSatisfaction_iff rest.1).mp pres

/-- The no-new-subsets conclusion for the ground lower rank suffices
for preservation of the entire I₀ axiom, including the computed ranks. -/
theorem Witness.ascends_of_no_new_subsets {height κ W X U graph : Point} (w : Witness height κ W X U graph)
    (γ : Ordinal V) (limit : RankStatement.SuccClosed γ) (oldHeight : height.val = (γ : V))
    (ords : ∀ α : Ordinal V, P (α : V)) (closed : ∀ z ⊆ W.val, P z) :
    Witness height.val κ.val W.val X.val U.val graph.val := by
  have same : height = (⟨γ,ords γ⟩ : Point) := Subtype.ext oldHeight
  have next : SetTheory.succ height = (⟨γ.succ,ords γ.succ⟩ : Point) :=
    Subtype.ext ((TransitiveClass.succ_val height).trans (congrArg SetTheory.succ oldHeight))
  have ground : W = cumulativeLevel (⟨γ,ords γ⟩ : Point) := w.lowerLevel.trans (congrArg cumulativeLevel same)
  have all : ∀ z ⊆ (cumulativeLevel (⟨γ,ords γ⟩ : Point)).val, P z := by rwa [← ground]
  have agrees := TransitiveClass.cumulativeLevel_val_of_no_new_subsets γ ords all
  exact w.ascends_at_limit γ limit oldHeight ((congrArg Subtype.val ground).trans (agrees γ (le_of_lt γ.lt_succ)))
    ((congrArg Subtype.val (w.carrier.trans (congrArg cumulativeLevel next))).trans (agrees γ.succ le_rfl)) ords

end PalomarI0469.I0Witness
