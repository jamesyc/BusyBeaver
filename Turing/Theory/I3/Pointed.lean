module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Turing.Theory.ZF.Axioms
public import Turing.Theory.I3.Model
public import Turing.SetTheory.Choice.Membership

open Turing.Logic.Membership

/-! The membership-calculus I₃ sentence over ZF with pointed ω-dependent choice. -/
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.FirstOrder.Internal (HasI3)
open Turing.SetTheory.Arithmetic
open Turing.SetTheory.Choice (PointedDC)
open Turing.SetTheory.Choice.Membership (pointedDCAxiom pointedDCAxiom_eval)

def zfPointedDCI3 : Turing.Logic.Membership.Theory :=
  Turing.Theory.I3.Membership.withI3
    (Turing.SetTheory.Choice.Membership.withPointedDC Turing.Theory.ZF.Axiom)

theorem models_zfPointedDCI3_iff {V : Type u} (E : V → V → Prop) (inh : Nonempty V) :
    zfPointedDCI3.Models E ↔
      Turing.Theory.ZF.Model E ∧ (∀ env, Turing.Logic.Membership.eval E pointedDCAxiom env) ∧ HasI3 E := by
  unfold zfPointedDCI3
  rw [Turing.Theory.I3.Membership.models_withI3_iff _ inh,
    Turing.SetTheory.Choice.Membership.models_withPointedDC_iff]
  exact and_assoc

theorem models_zfPointedDCI3_iff_of_foundationZF {V : Type u}
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    zfPointedDCI3.Models (fun x y : V => x ∈ y) ↔
      Turing.Theory.ZF.Model (fun x y : V => x ∈ y) ∧
        PointedDC V ∧ HasI3 (fun x y : V => x ∈ y) := by
  rw [models_zfPointedDCI3_iff _ inferInstance]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  constructor
  · intro choice
    let ⟨x⟩ := (inferInstance : Nonempty V)
    exact Turing.SetTheory.Choice.models_iff_pointed.mp
      ((pointedDCAxiom_eval (fun _ => x)).mp (choice _))
  · intro choice env
    exact (pointedDCAxiom_eval env).mpr (Turing.SetTheory.Choice.models_iff_pointed.mpr choice)

end Turing.Theory.I3
