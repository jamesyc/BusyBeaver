module
import Turing.Theory.I3.ZFC

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.ZF Turing.Theory.I3.Axiom Turing.Theory.I3.Model
  Turing.Theory.ZF.Compatibility Turing.SetTheory.ClassModel

open Turing.Logic.FirstOrder (Formula choiceAxiom)
open Turing.Theory.I3

example (p : Formula) :
    ZFCI3Axiom p = (Turing.Theory.ZF.Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom) := rfl

example : Turing.Logic.FirstOrder.ZFCI3Axiom = ZFCI3Axiom := rfl
