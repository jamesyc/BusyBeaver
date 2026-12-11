module
import Turing.Logic.Membership

open Turing.Logic.Membership

example (p : Formula) (n : Nat) (bounded : Bound p n) : Bound (.and p p) n :=
  ⟨bounded, bounded⟩

set_option warningAsError true in
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic Turing.Theory.ZF.Axioms
