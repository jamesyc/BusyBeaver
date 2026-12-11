module
import Turing.FirstOrder.DirectTranslation.Templates
import Turing.Arithmetic.Interpretation.OrdinarySyntax
import Turing.Logic.ProofTransfer.Contracts

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.LK.Completeness.CounterModel
  Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding
  Turing.Arithmetic.Interpretation.CodedRelational

open FFL FFL.FirstOrder
open Turing.FirstOrder Turing.Arithmetic.Interpretation

example {L : Language} [L.Eq] (p : Sentence L) :
    (DirectTemplates.identity L).translate (∼p) = ∼(DirectTemplates.identity L).translate p :=
  (DirectTemplates.identity L).translateAux_neg p

example {Host : Language} (ι : Interp Host) (e : Semiterm Host ℕ 0) :
    Jx ι e ⊤ = ⊤ := rfl
