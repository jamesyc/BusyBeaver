module
import Turing.ClassicalProof.Arithmetic.Terms

set_option warningAsError true in
assert_not_imported Turing.ClassicalProof.Arithmetic.Models Turing.RegisterMachine.ModelArithmetic
  Cryptids.Propositions

open Turing.ClassicalProof

example : (PATerm.add (.var 0) (.var 1)).subst 0 (.succ .zero) =
    .add (.succ .zero) (.var 1) := rfl
