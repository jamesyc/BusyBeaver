module
import Turing.Logic.Membership.ArithmeticSoundness

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Basic Turing.Theory.I3.NamedModels

open Turing.Logic.Membership

example {S : Type} (reading : ArithmeticReading S) {base extension : Theory}
    (included : ∀ p, base p → extension p) {φ : S} {ψ : Formula}
    (represented : reading.Represents base φ ψ) :
    reading.Represents extension φ ψ :=
  ArithmeticReading.Represents.extension reading base represented included
