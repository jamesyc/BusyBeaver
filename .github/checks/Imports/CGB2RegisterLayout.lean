module
import Turing.Calculus.CGB2.RegisterLayout

open Turing.Calculus.CGB2.RegisterLayout

-- A symbolic store has the same slot update law as a numerical store.
example (np top stack a d h scratch₁ scratch₂ pending next : String) :
    Turing.RegisterMachine.write (registers np top stack a d h scratch₁ scratch₂ pending) 1 next =
      registers np next stack a d h scratch₁ scratch₂ pending :=
  write_1 ..
