module
import Turing.Theory.I3.Model

set_option warningAsError true

assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I3.NamedModels

open Turing.Logic.Membership
open Turing.Theory.I3 (withI3 models_withI3_iff)
open Turing.Logic.FirstOrder.Internal (HasI3)

universe u

example (T : Theory) (M : Theory.Model.{u} T) : T.Consistent :=
  M.consistent

example (T : Theory) (E : Type → Type → Prop) :
    (withI3 T).Models E ↔ T.Models E ∧ HasI3 E :=
  models_withI3_iff T ⟨Nat⟩
