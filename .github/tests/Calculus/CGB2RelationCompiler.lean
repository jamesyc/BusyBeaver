module
import Turing.Calculus.CGB2.Semantics.RelationCompiler

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.Basic
  Turing.Logic.Membership.Foundation.Semantics.ToSource
  Turing.Calculus.CGB2.Semantics.FoundationRelationCompiler

open Turing.Calculus.CGB2.Semantics

example {V : Type} (mem R : V → V → Prop) (defined : DefRel mem R) :
    ∃ (p : Turing.Calculus.CGB2.Primitive.Formula) (s : Nat → V),
      ∀ t, (∀ i, 2 ≤ i → t i = s i) → (Holds mem t p.code ↔ R (t 1) (t 0)) :=
  matrix_of_defRel defined
