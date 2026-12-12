module
import Mathlib.ModelTheory.Syntax
import Foundation.FirstOrder.SetTheory.Basic.Model
import Turing.Arithmetic.Model.Language

/-! The consuming Lake project declares Foundation and mathlib before Turing.
This checks coexistence of the exact supported provider snapshots. -/

open Turing.Arithmetic.Model

example : L_arith.BoundedFormula Empty 0 :=
  eqFA (numTerm 2) (tAdd (tSucc tZero) tZero)
