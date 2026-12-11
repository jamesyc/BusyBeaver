module
import Turing.Logic.SecondIncompleteness

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Basic Turing.Theory.ZF.Nonprovability

open Turing.Logic

example {F : Type} {D : ImplicationalDeduction F} (B : DerivabilityData D)
    (consistent : ¬ D.proves D.falsum) :
    ¬ D.proves (D.imp (B.box D.falsum) D.falsum) :=
  B.no_proof_of_internal_consistency consistent

example (T : Membership.Theory) (B : DerivabilityData T.deduction)
    (consistent : T.Consistent) :
    ¬ T.Derives (.imp (B.box .bot) .bot) :=
  B.no_proof_of_internal_consistency consistent

example (T : Membership.Theory) (B : DerivabilityData T.closedDeduction)
    (consistent : T.Consistent) :
    ¬ T.closedDeduction.proves (T.closedDeduction.imp (B.box T.closedDeduction.falsum) T.closedDeduction.falsum) :=
  B.no_proof_of_internal_consistency consistent
