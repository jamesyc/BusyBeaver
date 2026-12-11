module
import Turing.Arithmetic.OmegaZF

assert_not_imported Turing.Arithmetic.OmegaZFC Turing.SetTheory.ExpandedZFCContext
  Turing.SetTheory.Membership.ZFC

open Turing.Logic.FirstOrder Turing.Logic.FirstOrder.Expanded

example {V : Type} {E : V → V → Prop} (model : ZFModel E) :
    GuardedArithmeticModel E (fun _ _ => False) (ZFModel E) :=
  GuardedArithmeticModel.ofZF model
