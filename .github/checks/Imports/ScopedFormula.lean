import Turing.Logic.Membership.ScopedFormula

open Turing.Logic.Membership ScopedFormula

example : (every fun x => someSet fun y => mem y x.weaken : ScopedFormula 0).formula =
    .all (.ex (.mem 0 1)) := rfl

#check_failure (someSet fun x => eq (x + 1) x : ScopedFormula 0)

example : (Level.ofNat? 1 1).isNone := rfl
