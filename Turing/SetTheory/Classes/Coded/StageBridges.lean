module
public import Turing.SetTheory.Coding.RelativeConstructible
public import Turing.SetTheory.Classes.EndEmbeddingStages

public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace Turing.SetTheory.Coding.ZFModel

theorem relativeConstructibleStage_eq_ordinary (X a : V) :
    relativeConstructibleStage X a = Classes.relativeConstructibleStage X a :=
  (Classes.relativeConstructibleStage_defines.iff ![relativeConstructibleStage X a, X, a]).mp
    ((relativeConstructibleStage_defines.iff ![relativeConstructibleStage X a, X, a]).mpr rfl)

theorem relativeConstructible_iff_ordinary (X x : V) :
    RelativeConstructible X x ↔ Classes.RelativeConstructible X x := by
  simp only [RelativeConstructible, Classes.RelativeConstructible, relativeConstructibleStage_eq_ordinary]

end Turing.SetTheory.Coding.ZFModel

namespace Turing.SetTheory.RelativeHierarchy

open Coding.ZFModel (relativeConstructibleStage relativeConstructibleStage_eq_ordinary)

theorem map_codedStage {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V W) (X : V) (tr : IsTransitive X) (α : Ordinal V) :
    j.toEmbedding (relativeConstructibleStage X α.val) =
      relativeConstructibleStage (j.toEmbedding X) (j.toEmbedding α.val) := by
  rw [relativeConstructibleStage_eq_ordinary, relativeConstructibleStage_eq_ordinary]
  exact j.map_relative_stage X tr α

end Turing.SetTheory.RelativeHierarchy
