module
import Turing.Theory.I3.Pointed

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.SetTheory.Choice.DependentChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Theory.I3
open Turing.SetTheory.Choice.Membership

example : Turing.Logic.Membership.Closed pointedDCAxiom :=
  pointedDCAxiom_closed

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    zfPointedDCI3.AssignmentValid (fun x y : V => x ∈ y) ↔
      Turing.Theory.ZF.Model (fun x y : V => x ∈ y) ∧
        Turing.SetTheory.Choice.PointedDC V ∧
        Turing.Logic.FirstOrder.Internal.HasI3 (fun x y : V => x ∈ y) :=
  models_zfPointedDCI3_iff_of_foundationZF
