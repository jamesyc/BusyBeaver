module
import Turing.SetTheory.Choice.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.Model Turing.Theory.ZF.Axioms Turing.SetTheory.Choice.DependentChoice

open Turing.Logic.Membership

example (base : Theory) {V : Type u} (E : V → V → Prop) :
    (Turing.SetTheory.Choice.Membership.withPointedDC base).AssignmentValid E ↔
      base.AssignmentValid E ∧ ∀ env, eval E Turing.SetTheory.Choice.Membership.pointedDCAxiom env :=
  Theory.assignmentValid_adjoin_iff base Turing.SetTheory.Choice.Membership.pointedDCAxiom E
