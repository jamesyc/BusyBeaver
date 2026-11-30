module
public import I0469.ChoiceForcingCharts
import all I0469.ConstructibleExtension

public section
namespace PalomarI0469.SetTheoryClosure
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem OrdinalCover.insert_one {C A : V} (populated : IsNonempty C) (cover : OrdinalCover C A) (b : V) :
    OrdinalCover C (insert b A) := by
  classical
  obtain ⟨α,f,fn,onto⟩ := cover
  let read (p : V) := if kpair.π₂ p = (α : V) then b else value f p
  have defined : ℒₛₑₜ-function₁[V] read := by
    let R (y p : V) := (kpair.π₂ p = (α : V) ∧ y = b) ∨ (kpair.π₂ p ≠ (α : V) ∧ y = value f p)
    have d : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact d.of_iff fun v => by by_cases h : kpair.π₂ (v 1) = (α : V) <;> simp [read,R,h]
  let inputs := C ×ˢ (α.succ : V)
  let g := functionGraphOver inputs read defined
  have valid : g ∈ (insert b A) ^ inputs := by
    apply functionGraphOver_function
    intro p hp
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_prod_iff.mp hp
    rcases mem_succ_iff.mp hi with rfl | early
    · simp [read]
    · have old : (⟨c,i⟩ₖ : V) ∈ C ×ˢ (α : V) := mem_prod_iff.mpr ⟨c,hc,i,early,rfl⟩
      have ne : i ≠ (α : V) := fun e => mem_irrefl _ (e ▸ early)
      have h := onto ▸ value_mem_range fn old
      exact mem_insert.mpr (.inr (by simpa only [read,kpair.π₂_kpair,ite_eq_right ne] using h))
  refine ⟨α.succ,g,valid,mem_ext_iff.mpr fun y => ⟨fun h => range_subset_of_mem_function valid y h,fun h => ?_⟩⟩
  rcases mem_insert.mp h with rfl | old
  · obtain ⟨c,hc⟩ := populated.nonempty
    have p : (⟨c,(α : V)⟩ₖ : V) ∈ inputs := mem_prod_iff.mpr ⟨c,hc,_,mem_succ_self _,rfl⟩
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨p,by simp [read]⟩)
  · obtain ⟨p,hit⟩ := mem_range_iff.mp (onto.symm ▸ old)
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn hit).1
    have ne : i ≠ (α : V) := fun e => mem_irrefl _ (e ▸ hi)
    letI := IsFunction.of_mem fn
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr
      ⟨mem_prod_iff.mpr ⟨c,hc,i,mem_succ_iff.mpr (.inr hi),rfl⟩,by
        simp only [read,kpair.π₂_kpair,ite_eq_right ne,value_of_entry hit]⟩)

end PalomarI0469.SetTheoryClosure
namespace PalomarI0469.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible relativeConstructibleStage)
open SetTheoryClosure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If every member of the adjoined parameter was already constructible,
one old stage contains its transitive descendants. Only the parameter and
the transitive base itself need to be adjoined to cover the initial stage. -/
theorem extension_initial_cover {X h : V} (transitive : IsTransitive X)
    (members : ∀ p ∈ h, RelativeConstructible X p)
    (covers : letI := class_zf X; ∀ S : ConstructiblePoint X, IsNonempty S → OrdinalCover (carrierPoint X) S)
    (inhabited : IsNonempty X) :
    letI := class_zf (extensionBase X h)
    OrdinalCover (⟨X,extension_has_base X h⟩ : ExtendedPoint X h)
      (⟨relativeConstructibleStage (extensionBase X h) (∅ : V),stage_in_class _ ⊥⟩ : ExtendedPoint X h) := by
  let B := extensionBase X h
  letI := class_zf B
  letI := class_zf X
  let lift (t : ConstructiblePoint X) : ExtendedPoint X h := ⟨t.val,extension_contains_class transitive h t.property⟩
  let C : ExtendedPoint X h := ⟨X,extension_has_base X h⟩
  let H : ExtendedPoint X h := ⟨h,extension_has_parameter X h⟩
  let base := carrierPoint B
  obtain ⟨β,bound⟩ := members_in_stage (X := X) (A := insert X h) (fun p hp => by
    rcases mem_insert.mp hp with rfl | old
    · exact base_in_class _
    · exact members _ old)
  let S : ConstructiblePoint X := ⟨relativeConstructibleStage X (β : V),stage_in_class X β⟩
  have boundH : h ⊆ S.val := fun p hp => bound p (mem_insert.mpr (.inr hp))
  have boundX : X ∈ S.val := bound X (mem_insert.mpr (.inl rfl))
  have padded : IsTransitive (insert h S.val) := ⟨fun p hp q hq => mem_insert.mpr (.inr (by
    rcases mem_insert.mp hp with rfl | old
    · exact boundH _ hq
    · exact (stages_transitive X β).transitive _ old _ hq))⟩
  have roots : ({X,h} : V) ⊆ insert h S.val := by
    intro p hp
    rcases mem_insert.mp hp with rfl | single
    · exact mem_insert.mpr (.inr boundX)
    · exact mem_insert.mpr (.inl (mem_singleton_iff.mp single))
  have baseBound : B ⊆ insert h S.val := by
    have incl := TransitiveClosure.transClosure_monotonic roots
    rwa [(TransitiveClosure.transClosure_eq_self_iff).mpr padded] at incl
  obtain ⟨α,g,fn,onto⟩ := covers S ⟨carrierPoint X,boundX⟩
  let δ := ((class_ordinal_iff (lift α.val)).mpr ((class_ordinal_iff α.val).mp α.ordinal)).toOrdinal
  have inOld := (class_function_iff g (carrierPoint X ×ˢ (α : ConstructiblePoint X)) S).mp fn
  have inNew : lift g ∈ (lift S) ^ (C ×ˢ (δ : ExtendedPoint X h)) := by
    apply (class_function_iff _ _ _).mpr
    rw [class_product_val] at inOld ⊢
    exact inOld
  have ontoNew : range (lift g) = lift S := by
    apply Subtype.ext
    rw [class_range_val]
    exact (class_range_val g).symm.trans (congrArg Subtype.val onto)
  have chart : OrdinalCover C (lift S) := ⟨δ,lift g,inNew,ontoNew⟩
  obtain ⟨a,ha⟩ := inhabited.nonempty
  have pop : IsNonempty C := ⟨⟨a,class_mem C.property ha⟩,ha⟩
  have full := (chart.insert_one pop H).insert_one pop base
  let Z : ExtendedPoint X h := ⟨relativeConstructibleStage B (∅ : V),stage_in_class B ⊥⟩
  have zero : Z.val = insert B B := stage_zero_of_transitive (TransitiveClosure.isTransitive_transClosure (x := ({X,h} : V)))
  apply full.subset
  · intro y hy
    rcases mem_insert.mp (zero ▸ (show y.val ∈ Z.val from hy)) with eq | contained
    · exact mem_insert.mpr (.inl (Subtype.ext eq))
    · rcases mem_insert.mp (baseBound y.val contained) with eq | old
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (Subtype.ext eq))))
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr old)))
  · refine ⟨base,?_⟩
    change B ∈ Z.val
    rw [zero]
    exact mem_insert.mpr (.inl rfl)

end PalomarI0469.RelativeHierarchy
