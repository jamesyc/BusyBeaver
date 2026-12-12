module
public import Turing.Search.Arithmetic.CounterExpressions
public import Turing.Calculus.SevenHead.Generic.Codes

/-! Arithmetic-model interpretations of tagged formula constructors. -/
@[expose] public section
namespace Turing.Calculus.TaggedExpressions
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Search.CounterExpressions
open Turing.Calculus.SevenHead.Generic (Codes)

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelCodes (radix : Nat) : Codes V :=
  ⟨modelTag radix 0, modelTag radix 1, modelTag radix 3, modelTag radix 2, 1⟩

end Turing.Calculus.TaggedExpressions
