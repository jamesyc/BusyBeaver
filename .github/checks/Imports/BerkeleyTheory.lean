module
import Turing.Theory.Berkeley.AxiomSemantics
import Turing.Logic.Membership.SigmaReading
import Turing.Theory.Berkeley.ZF

open Turing.Logic.Membership

open Turing.Logic.FirstOrder Turing.Theory.Berkeley

example : berkeleyAxiom =
    (UncheckedSetFormula.someSet fun omega => UncheckedSetFormula.someSet fun delta => berkeleyAt omega delta) 0 := rfl

example : Closed berkeleyAxiom := berkeleyAxiom_closed

example {V : Type} (E : V → V → Prop) (env : Nat → V) :
    eval E berkeleyAxiom env ↔ ∃ omega delta, IsBerkeley E omega delta := eval_berkeleyAxiom

example (h : Turing.Logic.FirstOrder.sigmaReading.Sound Turing.Theory.Berkeley.zfBerkeley) :
    Turing.Theory.Berkeley.zfBerkeley.Consistent := sigmaReading.consistent_of_soundness _ h
