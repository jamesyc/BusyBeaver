module
import Turing.Theory.Berkeley.Sentence

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.Berkeley.ZF
  Turing.Theory.Berkeley.AxiomSemantics Turing.SetTheory.Square.FromClassModel

open Turing.Theory.Berkeley

example : Turing.Logic.Membership.Closed berkeleyAxiom := berkeleyAxiom_closed
