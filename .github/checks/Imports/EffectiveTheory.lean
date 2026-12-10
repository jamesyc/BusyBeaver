import Turing.Calculus.SevenHead.Internal.Tait.EffectiveTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open Turing.Internal.Tait

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V) :
    Provable (effectiveTheory L.D) (^⊥ : V) ↔ L.Pr 1 :=
  L.effective_refutation_iff
