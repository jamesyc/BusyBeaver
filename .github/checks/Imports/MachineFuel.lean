module
import Turing.Machine.Fuel

open Turing.PartialRun

private def next (n : Nat) := some (n + 1)
private def stop (n : Nat) : Bool := decide (n < 2)

example : runExact next 0 0 = some 0 := rfl
example : searchWithin next stop 0 0 = some 0 := rfl
example : searchAfterFirst next stop 0 0 = none := rfl
example : searchAfterFirst next stop 1 0 = some 1 := rfl
