module
public import I0469.ChoiceForcingRestricted
public import I0469.ConstructibleExtension
public import I0469.BoundedPreimage

public section
namespace PalomarI0469.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible)
open I0451.Logic.SetAssignments (at_iff_mem_kpair)
open I0Witness (boundedPreimage mem_boundedPreimage class_preimage_val)
open InternalChoice SetTheoryClosure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X h : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [(ExtendedPoint X h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Old" => ConstructiblePoint X
local notation "New" => ExtendedPoint X h

/-- Agreement on subsets of the carrier transfers to subsets of any old
surjective image of that carrier. Decode the old inverse image with the
same function in the two transitive models. -/
theorem no_new_chart_subsets (transitive : IsTransitive X)
    (agree : ∀ a ⊆ X, RelativeConstructible (extensionBase X h) a → RelativeConstructible X a)
    (D q : Old) (map : q ∈ D ^ carrierPoint X) (onto : range q = D)
    (A : New) (included : A.val ⊆ D.val) : RelativeConstructible X A.val := by
  let C : New := ⟨X,extension_has_base X h⟩
  let f : New := ⟨q.val,extension_contains_class transitive h q.property⟩
  let pull := boundedPreimage C f A
  have raw : pull.val = boundedPreimage X q.val A.val := class_preimage_val C f A
  have sub : pull.val ⊆ X := fun z hz => (mem_boundedPreimage.mp (raw ▸ hz)).1
  let old : Old := ⟨pull.val,agree pull.val sub pull.property⟩
  have same : (range (q ↾ old)).val = A.val := by
    rw [class_range_val,class_restrict_val map]
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro found
      obtain ⟨z,edge⟩ := mem_range_iff.mp found
      obtain ⟨hit,inside⟩ := kpair_mem_restrict_iff.mp edge
      obtain ⟨_,t,ht,oldHit⟩ := mem_boundedPreimage.mp (raw ▸ inside)
      letI := IsFunction.of_mem ((class_function_iff q _ D).mp map)
      exact IsFunction.unique ((at_iff_mem_kpair _ _ _).mp oldHit) hit ▸ ht
    · intro hy
      have all : range q.val = D.val := (class_range_val q).symm.trans (congrArg Subtype.val onto)
      obtain ⟨z,hit⟩ := mem_range_iff.mp (all.symm ▸ included y hy)
      have hz := (mem_of_mem_functions ((class_function_iff q _ D).mp map) hit).1
      have inside : z ∈ old.val := raw.symm ▸ mem_boundedPreimage.mpr ⟨hz,y,hy,(at_iff_mem_kpair _ _ _).mpr hit⟩
      exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨hit,inside⟩)
  exact same ▸ (range (q ↾ old)).property

/-- Agreement on carrier subsets and an old chart for pairs allow DC on
carrier relations to pass to the extension. The branch is produced by
DC in the old model on its own ω. -/
theorem extension_carrier_choice (transitive : IsTransitive X)
    (agree : ∀ a ⊆ X, RelativeConstructible (extensionBase X h) a → RelativeConstructible X a)
    (dc : PointedDC Old) {q : Old} (map : q ∈ (carrierPoint X ×ˢ carrierPoint X) ^ carrierPoint X)
    (onto : range q = carrierPoint X ×ˢ carrierPoint X) :
    PointedOn (⟨X,extension_has_base X h⟩ : New) := by
  let C := carrierPoint X
  let D : New := ⟨X,extension_has_base X h⟩
  intro r a bound start total
  have raw : r.val ⊆ X ×ˢ X := by
    intro p hp
    let z : New := ⟨p,class_mem r.property hp⟩
    have hit : p ∈ (D ×ˢ D).val := bound z hp
    rwa [class_product_val] at hit
  have oldR := no_new_chart_subsets transitive agree (C ×ˢ C) q map onto r (by rw [class_product_val]; exact raw)
  let R : Old := ⟨r.val,oldR⟩
  let b : Old := ⟨a.val,class_mem (base_in_class X) start⟩
  have sb : R ⊆ C ×ˢ C := by
    intro z hz
    change z.val ∈ (C ×ˢ C).val
    rw [class_product_val]
    exact raw z.val hz
  have st (x : Old) (hx : x ∈ C) : ∃ y ∈ C, (⟨x,y⟩ₖ : Old) ∈ R := by
    let t : New := ⟨x.val,class_mem D.property hx⟩
    obtain ⟨z,hz,edge⟩ := total t hx
    let y : Old := ⟨z.val,class_mem C.property hz⟩
    exact ⟨y,hz,(class_entry_iff R x y).mpr ((class_entry_iff r t z).mp edge)⟩
  obtain ⟨s,sf,first,next⟩ := dc R C b sb start st
  let path : New := ⟨s.val,extension_contains_class transitive h s.property⟩
  have natOld := class_omega_val (X := X)
  have natNew := class_omega_val (X := extensionBase X h)
  have fn : path ∈ D ^ (ω : New) := (class_function_iff path _ D).mpr (by
    rw [natNew,← natOld]
    exact (class_function_iff s _ C).mp sf)
  refine ⟨path,fn,(class_entry_iff path 0 a).mpr ?_,fun n hn x y hx hy => ?_⟩
  · simpa only [zero_def,class_empty_val] using (class_entry_iff s 0 b).mp first
  · have inω : n.val ∈ (ω : Old).val := natOld.symm ▸ natNew ▸ (show n.val ∈ (ω : New).val from hn)
    let i : Old := ⟨n.val,class_mem (ω : Old).property inω⟩
    let u : Old := ⟨x.val,class_mem C.property (mem_of_mem_functions fn hx).2⟩
    let v : Old := ⟨y.val,class_mem C.property (mem_of_mem_functions fn hy).2⟩
    have left := (class_entry_iff s i u).mpr ((class_entry_iff path n x).mp hx)
    have right : (⟨SetTheory.succ i,v⟩ₖ : Old) ∈ s := (class_entry_iff s _ v).mpr (by
      simpa only [class_succ_val] using (class_entry_iff path (SetTheory.succ n) y).mp hy)
    exact (class_entry_iff r x y).mpr ((class_entry_iff R u v).mp (next i inω u v left right))

end PalomarI0469.RelativeHierarchy
