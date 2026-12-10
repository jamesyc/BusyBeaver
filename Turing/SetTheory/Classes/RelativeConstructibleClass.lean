module
public import Turing.SetTheory.Classes.RelativeConstructibleFormulas
public import Turing.SetTheory.Classes.TransitiveClass

/-! The relative constructible universe as a definable transitive class. -/
public section
namespace Turing.SetTheory.Classes
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance constructibleTransitiveClass (X : V) : TransitiveClass (RelativeConstructible X) where
  mem := class_mem
  defined := by
    let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
    exact DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X) (DefinableFunction.projection 0)

end Turing.SetTheory.Classes
