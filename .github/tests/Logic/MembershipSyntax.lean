module
import Turing.Logic.Membership
import Turing.Logic.Completeness
import Turing.Arithmetic.SigmaSyntax

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.SetTheory.Axioms.Semantics

example (T : Theory) (p : Formula) : Turing.Logic.Membership.Theory.Consistent (Turing.Logic.AxiomSet.adjoin T p) ↔ ¬ T.Derives (Neg p) :=
  Theory.consistent_adjoin_iff_not_derives_neg
