module
import Turing.Theory.I3.Sentence

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.Extension Turing.Theory.I3.Axiom Turing.Theory.I3.Model
  Turing.Theory.ZF.Axioms Turing.SetTheory.ClassModel

open Turing.Logic.FirstOrder

example : Closed i3Axiom := i3_closed

example : i3Axiom = Turing.Theory.I3.i3Axiom := rfl
