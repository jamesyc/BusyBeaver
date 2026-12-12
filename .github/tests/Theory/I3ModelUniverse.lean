module
import Turing.Theory.I3.Model

set_option warningAsError true

assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I3.NamedModels

open Turing.Logic.Membership
open Turing.Logic.FirstOrder.Internal (HasI3)

universe u

example (T : Theory) (M : Theory.NonemptyModel.{u} T) : T.Consistent :=
  M.consistent

example (T : Theory) (E : Type → Type → Prop) :
    (Turing.Theory.I3.Membership.withI3 T).AssignmentValid E ↔ T.AssignmentValid E ∧ HasI3 E :=
  Turing.Theory.I3.Membership.models_withI3_iff T ⟨Nat⟩
