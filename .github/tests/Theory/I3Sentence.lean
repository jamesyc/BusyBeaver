module
import Turing.Theory.I3.Sentence

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.Extension Turing.Theory.I3.NamedModels Turing.Theory.I3.Model
  Turing.Theory.ZF.Axioms Turing.SetTheory.Square.FromClassModel

example : Closed Turing.Theory.I3.i3Axiom := Turing.Theory.I3.i3_closed
