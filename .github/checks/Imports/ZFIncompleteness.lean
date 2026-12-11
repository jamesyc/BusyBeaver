module
import Turing.Theory.ZF.Nonprovability

open Turing.Logic.Membership

example (h : Turing.Theory.ZF.Consistent) (D : Turing.Theory.ZF.DerivabilityData) :
    ¬ Turing.Theory.ZF.Provable (.imp (D.box .bot) .bot) :=
  Turing.Theory.ZF.no_proof_of_internal_consistency D h

example : Turing.Logic.FirstOrder.SigmaFormula = Turing.Logic.FirstOrder.SigmaFormula := rfl
example : Turing.Logic.FirstOrder.sigmaReading = Turing.Logic.FirstOrder.sigmaReading := rfl
