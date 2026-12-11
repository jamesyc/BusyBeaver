module
import Turing.Theory.Berkeley.Sentence

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.Berkeley.Axiom
  Turing.Theory.Berkeley.AxiomSemantics Turing.SetTheory.ClassModel

open Turing.Theory.Berkeley

example : Turing.Logic.FirstOrder.Closed berkeleyAxiom := berkeleyAxiom_closed
