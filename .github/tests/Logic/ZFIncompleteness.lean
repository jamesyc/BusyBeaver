module
import Turing.Logic.Membership.SecondIncompleteness
import Turing.Theory.ZF.Basic

open Turing.Logic.Membership

example (h : Turing.Theory.ZF.Consistent) (D : Turing.Logic.DerivabilityData (Theory.deduction Turing.Theory.ZF.Axiom)) :
    ¬ Turing.Theory.ZF.Provable (.imp (D.box .bot) .bot) :=
  D.no_proof_of_internal_consistency h

example : Turing.Arithmetic.Syntax.SigmaFormula = Turing.Arithmetic.Syntax.SigmaFormula := rfl
example : Turing.Logic.FirstOrder.sigmaReading = Turing.Logic.FirstOrder.sigmaReading := rfl
