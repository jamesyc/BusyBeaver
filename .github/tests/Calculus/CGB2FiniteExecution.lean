module
import Turing.Calculus.CGB2.FiniteExecution

set_option warningAsError true in
assert_not_imported Turing.Calculus.CGB2.Native Turing.Arithmetic.Model.PA.Coding
  Turing.Calculus.CGB2.BeforeAX.Core

open Turing.Calculus.CGB2
universe u

example {Value : Type u} (ops : Operations Value) (axioms : AxiomPrefix Value) (m : Memory Value) :
    runCommands ops axioms [] m = some m := rfl

example {Value : Type u} {ops : Operations Value} {axioms : AxiomPrefix Value}
    {a b : List (Command Value)} {x y z : Memory Value}
    (first : RunsToOrHalts ops axioms a x y) (second : RunsToOrHalts ops axioms b y z) :
    RunsToOrHalts ops axioms (a ++ b) x z := first.append second
