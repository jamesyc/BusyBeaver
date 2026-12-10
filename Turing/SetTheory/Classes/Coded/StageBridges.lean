module
public import Turing.SetTheory.Coding.RelativeConstructible
public import Turing.SetTheory.Classes.EndEmbeddingStages

public section
namespace Turing.Theory.I0.Iteration.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory (MembershipEndEmbedding)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem coded_stage_eq (X α : V) :
    Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage X α =
      Turing.SetTheory.Classes.relativeConstructibleStage X α :=
  ((Turing.SetTheory.Classes.relativeConstructibleStage_defines (V := V)).iff
    ![Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage X α,X,α]).mp
      (((Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage_defines (V := V)).iff
        ![Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage X α,X,α]).mpr rfl)

theorem map_codedStage {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V W) (X : V) (tr : IsTransitive X) (α : Ordinal V) :
    j.toEmbedding (Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage X α.val) =
      Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage (j.toEmbedding X) (j.toEmbedding α.val) := by
  rw [coded_stage_eq, coded_stage_eq]
  exact j.map_relative_stage X tr α

end Turing.Theory.I0.Iteration.RelativeHierarchy
