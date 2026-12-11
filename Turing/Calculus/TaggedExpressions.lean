/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Turing.Search.Arithmetic.CounterExpressions
public import Turing.Calculus.SevenHead.Generic.Logic

/-! Tagged formula constructors use the shared, arity-indexed counter-expression
syntax and its natural/model evaluation and arithmetic graph theorems. -/
@[expose] public section
namespace Turing.Calculus.TaggedExpressions

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Search.CounterExpressions
open Turing.Calculus.SevenHead.Generic (Codes)

/-- Four constructor tags embedded in a caller-selected radix. -/
def expressionCodes {inputs : Nat} (radix : Nat) : Codes (CounterExpr inputs) :=
  ⟨.tagged radix 0, .tagged radix 1, .tagged radix 3, .tagged radix 2, .number 1⟩

/-- A graph for a closed expression; closedness is supplied when using `eval_closed`. -/
def closedGraph {inputs : Nat} (value : CounterExpr inputs) : 𝚺ᴬ₁.Semisentence 1 :=
  value.graphOn (fun _ => 0)

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelCodes (radix : Nat) : Codes V :=
  ⟨modelTag radix 0, modelTag radix 1, modelTag radix 3, modelTag radix 2, 1⟩

end Turing.Calculus.TaggedExpressions
