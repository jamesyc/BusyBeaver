module
public import Turing.SetTheory.Classes.RelativeConstructibleClass
public import Turing.SetTheory.Classes.RelativeConstructibleModel
public import Turing.SetTheory.Classes.TransitiveClassRanks

/-! Rank absoluteness through a cumulative level contained by a relative constructible class. -/
@[expose] public section

namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "W" => ConstructiblePoint X

theorem class_ordinal_iff (a : W) : IsOrdinal a ↔ IsOrdinal a.val :=
  TransitiveClass.ordinal_iff (P := RelativeConstructible X) a

/-- Containing an ambient level suffices for agreement at every smaller rank. -/
theorem class_level_val (bound : Ordinal V) (present : RelativeConstructible X (cumulativeLevel bound.val))
    (α : Ordinal V) (fits : α ≤ bound) :
    (cumulativeLevel (⟨α, ordinal_in_class X α⟩ : W)).val = cumulativeLevel α.val :=
  TransitiveClass.cumulativeLevel_val bound present (ordinal_in_class X) α fits

end Turing.SetTheory.Classes
