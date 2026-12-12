module
import Turing.Arithmetic.SigmaSyntax


set_option warningAsError true in
assert_not_imported Turing.Logic.Membership Turing.Logic.History
  Turing.SetTheory.Arithmetic.Internal Turing.Theory.ZF.Axioms

open Turing.Arithmetic.Syntax

private def term : ArithTerm := .add .one (.var 4)
private def formula : SigmaFormula := .exists_ (.literal .equal .negative term .zero)

private def termSize : ArithTerm → Nat :=
  ArithTerm.fold ⟨1, 1, fun _ => 1, fun l r => 1 + l + r, fun l r => 1 + l + r⟩

private def formulaSize : SigmaFormula → Nat :=
  SigmaFormula.fold termSize
    ⟨fun l r _ _ => 1 + l + r, fun l r => 1 + l + r, fun l r => 1 + l + r,
     fun p => 1 + p, fun t p => 1 + t + p⟩

example : formulaSize formula = 6 := rfl
