/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Turing.Encoding.Pairing.ModelDecode
public import Turing.Calculus.SevenHead.Generic.Logic

/-! Symbolic constructor trees preserve large Cantor-coded numerals
without evaluating them during a kernel check. -/
@[expose] public section
namespace Turing.Calculus.TaggedExpressions

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Internal
open Turing.Calculus.SevenHead.Generic (Codes)

def taggedNat (tag a b : Nat) : Nat := 4 * Turing.Encoding.Pairing.Cantor.pair b a + tag

namespace SymbolicFormula

/-- Retain Cantor numerals as expressions during the kernel checks. -/
inductive Value where
  | input (rank : Fin 9)
  | number (n : Nat)
  | packed (head tail : Value)
  | tagged (tag : Nat) (left right : Value)
  deriving DecidableEq

def Value.eval (r : Fin 9 → Nat) : Value → Nat
  | .input i => r i
  | .number n => n
  | .packed a b => Turing.Encoding.Pairing.Cantor.pair (a.eval r) (b.eval r)
  | .tagged tag a b => taggedNat tag (a.eval r) (b.eval r)

def Value.closed : Value → Bool
  | .input _ => false
  | .number _ => true
  | .packed a b | .tagged _ a b => a.closed && b.closed

end SymbolicFormula

open SymbolicFormula (Value)

def tagDef (tag : Nat) : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “out a b. ∃ p, !cantorDef p b a ∧ out = 4 * p + ↑(tag)”

namespace ArithmeticValue

/-- An arithmetic graph for the existing symbolic values. The constructors
remain symbolic, including the two closed numbers emitted by EXTRA. -/
def graph : Value → 𝚺ᴬ₁.Semisentence 10
  | .input i => .mkSigma “out. out = !!#i.succ”
  | .number n => .mkSigma “out. out = ↑(n)”
  | .packed a b =>
    let left := graph a
    let right := graph b
    .mkSigma “out. ∃ x y, !left x ⋯ ∧ !right y ⋯ ∧ !cantorDef out x y”
  | .tagged tag a b =>
    let left := graph a
    let right := graph b
    .mkSigma “out. ∃ x y, !left x ⋯ ∧ !right y ⋯ ∧ !(tagDef tag) out x y”

def graphOn {n : Nat} (value : Value) (slots : Fin 10 → Fin n) : 𝚺ᴬ₁.Semisentence n :=
  (graph value).rew (Rew.subst (fun i => #(slots i)))

end ArithmeticValue

def expressionCodes : Codes Value :=
  ⟨.tagged 0, .tagged 1, .tagged 3, .tagged 2, .number 1⟩

def headSlots : Fin 10 → Fin 5 := ![0, 1, 2, 3, 4, 1, 1, 1, 1, 1]
def bundleSlots : Fin 10 → Fin 4 := ![0, 1, 2, 3, 1, 1, 1, 1, 1, 1]

def closedGraph (value : Value) : 𝚺ᴬ₁.Semisentence 1 := ArithmeticValue.graphOn value (fun _ => 0)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelTag (tag : Nat) (a b : V) : V := 4 * cantor b a + (tag : V)

noncomputable def modelCodes : Codes V := ⟨modelTag 0, modelTag 1, modelTag 3, modelTag 2, 1⟩

theorem tagDef_eval (t : Nat) (out a b : V) : (tagDef t).val.Evalb ![out, a, b] ↔ out = modelTag t a b := by
  simp [tagDef, modelTag, Turing.Internal.cantor_defined.iff, numeral_eq_natCast]

namespace ArithmeticValue

noncomputable def modelEval (s : Fin 9 → V) : Value → V
  | .input i => s i
  | .number n => (n : V)
  | .packed a b => cantor (modelEval s a) (modelEval s b)
  | .tagged tag a b => modelTag tag (modelEval s a) (modelEval s b)

theorem graph_eval (value : Value) (v : Fin 10 → V) : (graph value).val.Evalb v ↔ v 0 = modelEval (v ·.succ) value := by
  induction value generalizing v with
  | input i => simp [graph, modelEval]
  | number n => simp [graph, modelEval, numeral_eq_natCast]
  | packed a b ha hb =>
    simp [graph, modelEval, ha, hb, Turing.Internal.cantor_defined.iff, BinderNotation.finSuccItr]
  | tagged tag a b ha hb =>
    simp [graph, modelEval, ha, hb, tagDef_eval, BinderNotation.finSuccItr]

theorem graphOn_eval {n : Nat} (value : Value) (slots : Fin 10 → Fin n) (v : Fin n → V) :
    (graphOn value slots).val.Evalb v ↔ v (slots 0) = modelEval (fun i => v (slots i.succ)) value := by
  simpa only [graphOn, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_substs,
    Semiterm.val_bvar, Function.comp_def] using graph_eval value (fun i => v (slots i))

theorem eval_closed (e : Value) (closed : e.closed = true) (s : Fin 9 → V) :
    modelEval s e = (e.eval (fun _ => 0) : V) := by
  induction e with
  | input i => simp [SymbolicFormula.Value.closed] at closed
  | number n => rfl
  | packed a b left right | tagged _ a b left right =>
    obtain ⟨aClosed, bClosed⟩ := Bool.and_eq_true_iff.mp closed
    simp [modelEval, modelTag, SymbolicFormula.Value.eval, taggedNat,
      left aClosed, right bClosed, Nat.cast_add, Nat.cast_mul, cantor_cast]

end ArithmeticValue

end Turing.Calculus.TaggedExpressions
