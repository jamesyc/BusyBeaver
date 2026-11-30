module
public import I0469.I0InverseReflectionReduction
public import I0469.ConstructibleHull
public import I0469.SetForcingCheckStages

public section
namespace PalomarI0469.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (relativeConstructibleStage)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The inclusion of a transitive ZF hull is a membership end-embedding.
Hence it computes the ambient constructible level at each ordinal it
contains, even if all its ordinals are bounded in the ambient model. -/
theorem stage_val_at_internal_ordinal {P : V → Prop} [TransitiveClass P]
    [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (C : Subtype P) (tr : IsTransitive C.val) (α : Ordinal (Subtype P)) :
    (relativeConstructibleStage C α.val).val = relativeConstructibleStage C.val α.val.val := by
  let inc : SetForcing.MembershipEndEmbedding (Subtype P) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,eq⟩ => eq.symm ▸ hz⟩ }
  exact inc.map_relative_stage C ((TransitiveClass.transitive_iff C).mpr tr) α

end PalomarI0469.InverseReflection
