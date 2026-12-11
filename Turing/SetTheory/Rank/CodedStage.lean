module
public import Turing.SetTheory.Choice.CodedClosedChoice
public import Turing.SetTheory.Rank.FoundationSemantics

@[expose] public section

open Turing.SetTheory
namespace Turing.SetTheory.RankStage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

def Equation (L a : V) : Prop := ∀ x, x ∈ a ↔ ∃ b ∈ L, b ∈ a ∧ x ⊆ b


def Filled (D j U : V) : Prop :=
  (∃ p ∈ D, ¬ClosedChoice.Edge j p p ∧ ∀ a ∈ D, ∀ b ∈ a, b ⊆ p) ∧ j ∈ U

end Turing.SetTheory.RankStage
