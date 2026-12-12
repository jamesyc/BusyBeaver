module
public import Turing.Arithmetic.OmegaZF
import Turing.SetTheory.Arithmetic.OmegaAgreement

open Turing.Arithmetic.Syntax
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.Logic.FirstOrder Turing.OmegaInterpretation

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {G : V → V → Prop} {base : Prop}
    [Expanded.GuardedArithmeticBase (fun x y : V => x ∈ y) base]
    {laws : Expanded.GuardedArithmeticModel (fun x y : V => x ∈ y) G base}
    {inh : Nonempty V} (D : Expanded.OmegaDomain laws inh) (p : SigmaFormula)
    (env : Nat → arithmeticTranslation.Model V) :
    p.value env ↔ p.value (guardedPointsEquiv D ∘ env) :=
  guarded_sigma_equiv D p env
