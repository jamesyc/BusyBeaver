module
import Turing.Arithmetic.GuardedArithmetic
import Turing.Arithmetic.OmegaInduction

/-! Guarded arithmetic admits a carrier above Type and independent parameter universes. -/

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Arithmetic.OmegaZF
  Turing.Arithmetic.OmegaZFC

open Turing.Logic.FirstOrder Turing.Logic.FirstOrder.Expanded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

universe u v

variable {V : Type (u + 1)} {E G : V → V → Prop} {base : Prop}
variable [GuardedArithmeticBase E base]
variable {model : GuardedArithmeticModel E G base} {inhabited : Nonempty V}

example (D : OmegaDomain model inhabited) (a : D.Points) : a + 0 = a := D.plus_zero a

noncomputable example {S R : (V → V → Prop) → Prop}
    (restricted : GuardedArithmeticModel E G base S R) : OmegaDomain restricted inhabited :=
  OmegaDomain.ofModel restricted inhabited

omit [GuardedArithmeticBase E base] in
example {S R : (V → V → Prop) → Prop}
    {restricted : GuardedArithmeticModel E G base S R}
    (D : OmegaDomain restricted inhabited) {ξ : Type v}
    (formula : Semiformula ℒₒᵣ ξ 1) (parameters : ξ → D.Points) :
    Expanded.Bound (guardedArithmetic D formula parameters) 1 :=
  guardedArithmetic_scope D formula parameters

example (D : OmegaDomain model inhabited) {ξ : Type v}
    (formula : Semiformula ℒₒᵣ ξ 1) (parameters : ξ → D.Points)
    (zero : formula.Eval (fun _ => 0) parameters)
    (step : ∀ n, formula.Eval (fun _ => n) parameters →
      formula.Eval (fun _ => D.successor n) parameters) :
    ∀ n, formula.Eval (fun _ => n) parameters := D.induction formula parameters zero step
