module
public import I0469.RankForcingGround
public import I0469.SetForcingGenericSubsetAgreement

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible)
open RelativeHierarchy SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- Inclusion of the constructible ground in the model obtained by
adjoining the normalized diagonal. -/
@[expose] def DiagonalGround.inclusion : MembershipEndEmbedding A B where
  toFun x := ⟨x.val,extension_contains_class d.transitive k x.property⟩
  inj' := fun _ _ eq => Subtype.ext (congrArg (fun z : B => z.val) eq)
  mem_image y x := ⟨fun hx => ⟨⟨y.val,class_mem x.property hx⟩,hx,rfl⟩,fun ⟨_,hx,eq⟩ => eq.symm ▸ hx⟩

/-- A prefix forcing and a pool of names contained in the carrier give
the same subsets of the evaluated pool in both generic extensions. -/
theorem DiagonalGround.prefix_subset_agreement :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ {P o one names : A}, P ⊆ carrierPoint Y → names ⊆ carrierPoint Y →
      ∀ (laws : Iteration.OrderLaws P o one) (H : GroundGeneric (f P) (Refines (f o))),
        let G := e.restrictGeneric H
        let big := e.map_order_laws laws
        let N := genericNameModel big.2.1 H big.1
        ∃ L : MembershipEndEmbedding (GenericExtension laws.2.1 G laws.1) (GenericExtension big.2.1 H big.1),
          (∀ x : A, L.toEmbedding ((genericNameModel laws.2.1 G laws.1).val x) = N.val (f x)) ∧
          (∀ x : A, L.toEmbedding (check laws.2.1 G laws.1 one x) = check big.2.1 H big.1 (f one) (f x)) ∧
          ∀ y ⊆ N.val (f (names ×ˢ P)), ∃ x, L.toEmbedding x = y := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  let C := carrierPoint Y
  have cover : ∀ y ⊆ f C, ∃ x : A, f x = y := by
    intro y sub
    have contained : y.val ⊆ Y := (class_subset_iff y (f C)).mp sub
    exact ⟨⟨y.val,d.subsets y.val contained y.property⟩,rfl⟩
  obtain ⟨q,fn,onto⟩ := d.presentation.square
  have product := e.subset_agreement_image fn onto cover
  dsimp only
  intro P o one names small namesSmall laws H
  have subP (y : B) (hy : y ⊆ f P) := cover y (subset_trans hy (e.check_subset small))
  have pairs : names ×ˢ P ⊆ C ×ˢ C := by
    intro z hz
    obtain ⟨x,hx,p,hp,rfl⟩ := mem_prod_iff.mp hz
    exact mem_prod_iff.mpr ⟨x,namesSmall x hx,p,small p hp,rfl⟩
  have lifted := e.extendGeneric_subset_agreement subP laws (e.restrictGeneric H)
    (fun y hy => product y (subset_trans hy (e.check_subset pairs)))
  dsimp only at lifted
  rwa [e.extendGeneric_restrictGeneric subP H] at lifted

include d in
/-- Every subset of the carrier in the normalized outer model belongs
to that model's own constructible class on the carrier. -/
theorem DiagonalGround.internal_subsets :
    letI := class_zf (extensionBase Y k)
    let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
    ∀ a ⊆ C, RelativeConstructible C a := by
  letI := class_zf (extensionBase Y k)
  let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
  dsimp only
  intro a sub
  exact (TransitiveClass.constructible_iff C d.transitive (class_ordinal (extensionBase Y k))
    (definableSubsets_val (P := RelativeConstructible (extensionBase Y k))) a).mpr
    (d.subsets a.val ((class_subset_iff a C).mp sub) a.property)

end PalomarI0469.SetForcing
