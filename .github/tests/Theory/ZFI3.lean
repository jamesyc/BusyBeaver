module
import Turing.Theory.I3.ZF

open Turing.Logic.Membership
open Turing.Theory.ZF

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.ZFC Turing.Theory.I3.NamedModels Turing.Theory.I3.Model
  Turing.SetTheory.Axioms.Semantics Turing.SetTheory.Square.FromClassModel

open Turing.Logic.Membership
open Turing.Theory.I3

example (p : Formula) : ZFI3Axiom p = (Turing.Theory.ZF.Axiom p ∨ p = i3Axiom) := rfl

example : Turing.Theory.I3.ZFI3Axiom = ZFI3Axiom := rfl

example {V : Type} (E : V → V → Prop) :
    ZFI3Model E ↔ Turing.Theory.ZF.Model E ∧ (∀ env, eval E i3Axiom env) := by
  rw [show ZFI3Model E = (Turing.Theory.I3.Membership.withI3 Turing.Theory.ZF.Axiom).AssignmentValid E from rfl,
    Turing.Theory.I3.Membership.withI3, Turing.Logic.AxiomSet.adjoin, Theory.assignmentValid_extend_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => h i3Axiom rfl, fun h _ hp => hp ▸ h⟩
