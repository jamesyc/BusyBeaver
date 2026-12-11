module
import Turing.Theory.ZF.Nonprovability

example (h : Turing.Theory.ZF.Consistent) (D : Turing.Theory.ZF.DerivabilityData) :
    ¬ Turing.Theory.ZF.Provable (.imp (D.box .bot) .bot) :=
  Turing.Theory.ZF.no_proof_of_internal_consistency D h

example : Turing.Theory.ZF.SigmaFormula = Turing.Logic.FirstOrder.SigmaFormula := rfl
example : Turing.Theory.ZF.sigmaReading = Turing.Logic.FirstOrder.sigmaReading := rfl
