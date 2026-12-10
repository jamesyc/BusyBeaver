import Turing.Theory.I3.Sentence

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.Axiom Turing.Theory.I3.Model Turing.SetTheory.ClassModel

open Turing.Logic.FirstOrder

example : Closed i3Axiom := i3_closed
