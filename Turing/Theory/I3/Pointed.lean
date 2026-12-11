module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Turing.Theory.ZF.Axioms
public import Turing.Theory.I3.Model
public import Turing.SetTheory.Choice.PointedSentence
public import Turing.Logic.Membership.Foundation.Semantics.ToSource

open Turing.Logic.Membership

/-! The membership-calculus I₃ sentence over ZF with pointed ω-dependent choice. -/
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.FirstOrder.Internal (HasI3)
open Turing.SetTheory.Arithmetic
open Turing.Logic.Membership.Foundation (toSource toSource_eval)
open Turing.SetTheory.Choice (PointedDC pointedSentence)

/-- Translate the Foundation choice sentence into the membership calculus. -/
def pointedDCAxiom : Turing.Logic.Membership.Formula :=
  toSource (Rewriting.emb pointedSentence : SetTheoryProposition)

theorem pointedDCAxiom_closed : Turing.Logic.Membership.Closed pointedDCAxiom :=
  (Turing.Logic.Membership.checkBound_sound _ _).mp (by decide +kernel)

def zfPointedDCI3 : Turing.Logic.Membership.Theory :=
  Turing.Theory.I3.withI3
    (Turing.Logic.Membership.Theory.extend Turing.Theory.ZF.Axiom (· = pointedDCAxiom))

theorem models_zfPointedDCI3_iff {V : Type u} (E : V → V → Prop) (inh : Nonempty V) :
    zfPointedDCI3.Models E ↔
      Turing.Theory.ZF.Model E ∧ (∀ env, Turing.Logic.Membership.eval E pointedDCAxiom env) ∧ HasI3 E := by
  unfold zfPointedDCI3
  rw [Turing.Theory.I3.models_withI3_iff _ inh, Turing.Logic.Membership.Theory.models_extend_iff]
  constructor
  · rintro ⟨⟨zf, choice⟩, i3⟩
    exact ⟨zf, choice _ rfl, i3⟩
  · rintro ⟨zf, choice, i3⟩
    exact ⟨⟨zf, fun _ eq => eq.symm ▸ choice⟩, i3⟩

theorem pointedDCAxiom_eval {V : Type} [SetStructure V] [Nonempty V] (env : Nat → V) :
    Turing.Logic.Membership.eval (fun x y : V => x ∈ y) pointedDCAxiom env ↔
      V↓[ℒₛₑₜ] ⊧ pointedSentence := by
  simpa [pointedDCAxiom, models_iff, Semiformula.Realize, Matrix.empty_eq] using
    (toSource_eval (Rewriting.emb pointedSentence : SetTheoryProposition) env).symm

theorem models_zfPointedDCI3_iff_of_foundationZF {V : Type}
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
