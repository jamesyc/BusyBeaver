module
import Turing.SetTheory.Choice.PointedSentence

assert_not_imported Turing.SetTheory.Choice.FromChoice Turing.SetTheory.Choice.DependentChoice
  Turing.SetTheory.Choice.OrdinalEnumeration Foundation.FirstOrder.SetTheory.ZF.ZF

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.SetTheory.Choice

example {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* Turing.SetTheory.Choice.Foundation.withPointedDC base ↔ V↓[ℒₛₑₜ] ⊧* base ∧ PointedDC V :=
  Turing.SetTheory.Choice.Foundation.models_withPointedDC_iff base
