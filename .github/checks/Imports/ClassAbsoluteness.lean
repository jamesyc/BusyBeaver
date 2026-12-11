module
import Turing.SetTheory.Classes.Coded.TransitiveClassStages
import Turing.SetTheory.Classes.TransitiveClassRanks
import Turing.SetTheory.Choice.CarrierEnumeration

set_option warningAsError true

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Classes (TransitiveClass RelativeConstructible relativeConstructibleStage)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
  [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example (base a : Subtype P) (transitive : IsTransitive base.val)
    (ordinal : IsOrdinal a) :
    (relativeConstructibleStage base a).val = relativeConstructibleStage base.val a.val :=
  TransitiveClass.stage_val base transitive a ordinal

example (base : Subtype P) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (a : Ordinal V) :
    (relativeConstructibleStage base (⟨a, ordinals a⟩ : Subtype P)).val =
      relativeConstructibleStage base.val a.val :=
  TransitiveClass.stage_val_at_ambient_ordinal base transitive ordinals a

example (base : Subtype P) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (x : Subtype P) :
    RelativeConstructible base x ↔ RelativeConstructible base.val x.val :=
  TransitiveClass.constructible_iff base transitive ordinals x

example (base : Subtype P) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (a : Ordinal V) :
    (Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage base
      (⟨a, ordinals a⟩ : Subtype P)).val =
      Turing.SetTheory.Coding.ZFModel.relativeConstructibleStage base.val a.val :=
  TransitiveClass.coded_stage_val_at_ambient_ordinal base transitive ordinals a

example (base : Subtype P) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (x : Subtype P) :
    Turing.SetTheory.Coding.ZFModel.RelativeConstructible base x ↔
      Turing.SetTheory.Coding.ZFModel.RelativeConstructible base.val x.val :=
  TransitiveClass.coded_constructible_iff base transitive ordinals x

#check TransitiveClass.cumulativeLevel_val
#check Turing.SetTheory.Choice.choice_of_ordinal_enumerations
#check Turing.SetTheory.Choice.choice_of_carrier_enumeration
