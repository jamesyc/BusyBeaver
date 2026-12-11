module
import Turing.Arithmetic.Model.Language


set_option warningAsError true in
assert_not_imported Turing.Arithmetic.Model.Semantics Turing.Arithmetic.Model.PA.Axioms
  Turing.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic.Model

open Turing.Arithmetic.Model
example : L_arith.BoundedFormula Empty 0 := eqFA (numTerm 2) (tAdd (tSucc tZero) tZero)
