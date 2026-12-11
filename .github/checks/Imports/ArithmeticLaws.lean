module
import Turing.Arithmetic.Model.BasicLaws
import Turing.Arithmetic.Model.Induction

set_option warningAsError true in
assert_not_imported Turing.Arithmetic.Model.PA.Axioms Turing.Arithmetic.Model.PA.Coding
  Turing.Theory.ZF.Axioms

open FirstOrder FirstOrder.Language Turing.Arithmetic.Model

example {A : Type} [L_arith.Structure A] (laws : BasicLaws A) (x : A) :
    addA A x (zeroA A) = x := laws.add_zero x

example (family : InductionFamily) {A : Type} [L_arith.Structure A]
    (model : A ⊨ family.theory) : family.Holds A := family.holds_of_model model
