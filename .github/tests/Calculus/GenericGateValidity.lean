module
import Turing.Calculus.CGB2.Semantics.GateValidity

set_option warningAsError true in
assert_not_imported Turing.SetTheory.GateModel.OfZF
  Turing.SetTheory.Hulls.ScottHull Turing.Calculus.CGB2.Semantics.ZF

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.GateModel

example {V : Type*} [SetStructure V] [GateHull V] :
    Turing.Calculus.CGB2.Semantics.GateValid (fun x y : V => x ∈ y) :=
  Turing.Calculus.CGB2.Semantics.gateValid_of_gateHull
