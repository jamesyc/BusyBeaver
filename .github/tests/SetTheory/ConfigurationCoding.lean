module
import Turing.SetTheory.ConfigurationCoding

set_option warningAsError true

assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.Basic

open Turing.SetTheory.Arithmetic

example {V : Type} (E : V → V → Prop) (s : Turing.Logic.FirstOrder.Internal.Configuration V) :
    Valid E s ↔ NatObject E s.state ∧ NatObject E s.left ∧ NatObject E s.right := Iff.rfl
