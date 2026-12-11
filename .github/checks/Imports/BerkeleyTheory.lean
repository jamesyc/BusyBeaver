module
import Turing.Theory.Berkeley.AxiomSemantics
import Turing.Theory.Berkeley.Soundness

open Turing.Logic.FirstOrder Turing.Theory.Berkeley

example : berkeleyAxiom =
    (SetFormula.someSet fun omega => SetFormula.someSet fun delta => berkeleyAt omega delta) 0 := rfl

example : Closed berkeleyAxiom := berkeleyAxiom_closed

example {V : Type} (E : V → V → Prop) (env : Nat → V) :
    eval E berkeleyAxiom env ↔ ∃ omega delta, IsBerkeley E omega delta := eval_berkeleyAxiom

example (h : Turing.Theory.Berkeley.ArithmeticSigma1Sound) :
    Turing.Theory.Berkeley.Consistent := consistent_of_arithmetic_soundness h
