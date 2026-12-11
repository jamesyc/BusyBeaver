module
import Turing.Theory.I3.FiniteSyntax

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.SetTheory.Forcing.AmenableOrder

open Turing.Logic.FirstOrder
open Turing.SetTheory.Arithmetic (At)
open Turing.Theory.I3

def fifthVariableFormula : LocalFormula 5 :=
  .bind 4 (.conj (.member 4 0) (.neg (.equal 4 1)))

example {V : Type} {E : V → V → Prop} (model : ZFModel E) (inhabited : Nonempty V)
    {w height stage graph : V} (witness : Witness E w height stage graph)
    (s t : Fin 5 → V) (inside : ∀ i, E (s i) stage)
    (mapped : ∀ i, At E graph (s i) (t i)) :
    fifthVariableFormula.eval E (fun x => E x stage) s ↔
      fifthVariableFormula.eval E (fun x => E x stage) t :=
  witness.preserves_finite_formula model inhabited fifthVariableFormula s t inside mapped
