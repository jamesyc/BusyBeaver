module
public import Turing.SetTheory.Classes.Subclass
public import Turing.SetTheory.Choice.EndEmbedding
public import Turing.SetTheory.Classes.Coded.BoundedPreimage
public import Turing.Theory.I0.Iteration.Choice.ChoiceForcingRestricted
public import Turing.SetTheory.Classes.Coded.Extension

public section
namespace Turing.Theory.I0.Iteration.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel (RelativeConstructible)
open InternalChoice Turing.SetTheory.Graphs.DefinableClosure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X h : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [(ExtendedPoint X h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Old" => ConstructiblePoint X
local notation "New" => ExtendedPoint X h

attribute [local irreducible] RelativeConstructible extensionBase

set_option maxHeartbeats 600000 in
/-- Agreement on carrier subsets and an old chart for pairs allow DC on
carrier relations to pass to the extension. The branch is produced by
DC in the old model on its own ω. -/
theorem extension_carrier_choice (transitive : IsTransitive X)
    (agree : ∀ a ⊆ X, RelativeConstructible (extensionBase X h) a → RelativeConstructible X a)
    (dc : PointedDC Old) {q : Old} (map : q ∈ (carrierPoint X ×ˢ carrierPoint X) ^ carrierPoint X)
    (onto : range q = carrierPoint X ×ˢ carrierPoint X) :
    PointedOn (⟨X,extension_has_base X h⟩ : New) := by
  let inc : ∀ ⦃a : V⦄, RelativeConstructible X a → RelativeConstructible (extensionBase X h) a :=
    fun {_} => extension_contains_class transitive h
  let C := carrierPoint X
  let j : Turing.SetTheory.MembershipEndEmbedding Old New :=
    Turing.SetTheory.Classes.TransitiveClass.subclassEmbedding inc
  have subsets : j.PreservesSubsets C :=
    (Turing.SetTheory.Classes.TransitiveClass.subclass_preservesSubsets_iff inc C).mpr agree
  have pairSubsets : j.PreservesSubsets (C ×ˢ C) :=
    Turing.SetTheory.MembershipEndEmbedding.PreservesSubsets.of_surjection j subsets map onto
  have oldDC : Turing.SetTheory.Choice.PointedOn C := fun r => dc r C
  change Turing.SetTheory.Choice.PointedOn (j.toEmbedding C)
  exact j.map_pointedOn pairSubsets oldDC

end Turing.Theory.I0.Iteration.RelativeHierarchy
