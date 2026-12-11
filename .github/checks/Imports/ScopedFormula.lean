module
import Turing.Logic.Membership.ScopedFormula
import Turing.Logic.Membership.UncheckedSetFormula

open Turing.Logic.Membership

open Turing.Logic.Membership ScopedFormula

example : (every fun x => someSet fun y => mem y x.weaken : ScopedFormula 0).formula =
    .all (.ex (.mem 0 1)) := rfl

#check_failure (someSet fun x => eq (x + 1) x : ScopedFormula 0)

example : (Level.ofNat? 1 1).isNone := rfl

-- The bounded construction emits the historical subset formula, binder for binder.
example : (every fun a => every fun b => eachIn a.weaken fun x =>
    mem x b.weaken : ScopedFormula 0).formula =
    (Turing.Logic.Membership.UncheckedSetFormula.every fun a =>
      Turing.Logic.Membership.UncheckedSetFormula.every fun b =>
        Turing.Logic.Membership.UncheckedSetFormula.subset a b) 0 := rfl
