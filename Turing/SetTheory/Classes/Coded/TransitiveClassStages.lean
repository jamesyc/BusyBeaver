module

public import Turing.SetTheory.Classes.Coded.StageBridges
public import Turing.SetTheory.Classes.TransitiveClassStages

/-! Transfer the ordinary class-stage theorems to the coded construction.
Both constructions satisfy the same Foundation formula for each stage. -/
@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Turing.SetTheory.Classes.TransitiveClass

open Coding.ZFModel (relativeConstructibleStage_eq_ordinary relativeConstructible_iff_ordinary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem coded_stage_val (X : Subtype P) (transitive : IsTransitive X.val)
    (a : Subtype P) (ordinal : IsOrdinal a) :
    (Coding.ZFModel.relativeConstructibleStage X a).val =
      Coding.ZFModel.relativeConstructibleStage X.val a.val := by
  simpa only [relativeConstructibleStage_eq_ordinary] using stage_val X transitive a ordinal

theorem coded_stage_val_at_ambient_ordinal (X : Subtype P) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (a : Ordinal V) :
    (Coding.ZFModel.relativeConstructibleStage X (⟨a, ordinals a⟩ : Subtype P)).val =
      Coding.ZFModel.relativeConstructibleStage X.val a.val := by
  simpa only [relativeConstructibleStage_eq_ordinary] using
    stage_val_at_ambient_ordinal X transitive ordinals a

theorem coded_constructible_iff (X : Subtype P) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (x : Subtype P) :
    Coding.ZFModel.RelativeConstructible X x ↔ Coding.ZFModel.RelativeConstructible X.val x.val := by
  simpa only [relativeConstructible_iff_ordinary] using constructible_iff X transitive ordinals x

theorem contains_coded_constructible (X : Subtype P) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P a.val) {x : V} (formed : Coding.ZFModel.RelativeConstructible X.val x) : P x :=
  contains_constructible X transitive ordinals ((relativeConstructible_iff_ordinary _ _).mp formed)

end Turing.SetTheory.Classes.TransitiveClass
