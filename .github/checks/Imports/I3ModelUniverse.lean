module
import Turing.Theory.I3.Model

open Turing.Logic.Membership
open Turing.Logic.FirstOrder (withI3 models_withI3_iff)
open Turing.Logic.FirstOrder.Internal (HasI3)

universe u

example (T : Theory) (M : Theory.Model.{u} T) : T.Consistent :=
  M.consistent

example (T : Theory) (E : Type → Type → Prop) :
    (withI3 T).SatisfiesTheory E ↔ T.SatisfiesTheory E ∧ HasI3 E :=
  models_withI3_iff T ⟨Nat⟩
