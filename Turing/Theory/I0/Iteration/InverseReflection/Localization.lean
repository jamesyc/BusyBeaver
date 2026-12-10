module
public import Turing.SetTheory.Classes.Coded.StageBridges
public import Turing.Theory.I0.Iteration.Classes.Hull
public import Turing.Theory.I0.Iteration.InverseReflection.Reduction
public import Turing.SetTheory.Forcing.CheckEmbedding

public section
namespace Turing.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel (relativeConstructibleStage)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The inclusion of a transitive ZF hull is a membership end-embedding.
Hence it computes the ambient constructible level at each ordinal it
contains, even if all its ordinals are bounded in the ambient model. -/
theorem stage_val_at_internal_ordinal {P : V → Prop} [TransitiveClass P]
    [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (C : Subtype P) (tr : IsTransitive C.val) (α : Ordinal (Subtype P)) :
    (relativeConstructibleStage C α.val).val = relativeConstructibleStage C.val α.val.val := by
  let inc : Turing.SetTheory.MembershipEndEmbedding (Subtype P) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,eq⟩ => eq.symm ▸ hz⟩ }
  exact Turing.Theory.I0.Iteration.RelativeHierarchy.map_codedStage inc C ((TransitiveClass.transitive_iff C).mpr tr) α

end Turing.Theory.I0.Iteration.InverseReflection
