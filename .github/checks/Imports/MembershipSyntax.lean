module
import Turing.Logic.Syntax
import Turing.Logic.Completeness
import Turing.Arithmetic.SigmaSyntax

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.Compatibility
open Turing.Logic.Membership

example (T : Theory) (p : Formula) : (T.add p).Consistent ↔ ¬ T.Derives (Neg p) :=
  Theory.consistent_add_iff_not_derives_neg
