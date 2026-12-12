module
import Turing.Logic.BinaryEndpoints.Syntax

open Turing.Machine.Binary Turing.Logic.Membership

example {Q : Type v} (labels : StateEncoding Q) (q : Q) {d : Nat}
    (c : UncheckedSetFormula.Levels) (hc : UncheckedSetFormula.inScope d c) :
    UncheckedSetFormula.Scoped d (Observation.erase (Observation.atConfiguration labels q 1 2) c) :=
  Observation.scope _ hc
