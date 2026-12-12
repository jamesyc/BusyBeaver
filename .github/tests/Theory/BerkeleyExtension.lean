module
import Turing.Theory.Berkeley.AxiomSemantics

set_option warningAsError true

assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.Berkeley.ZF

open Turing.Logic.Membership Turing.Theory.Berkeley

universe u

example (base : Theory) (p : Formula) :
    Turing.Theory.Berkeley.Membership.withBerkeley base p ↔ base p ∨ p = berkeleyAxiom := Iff.rfl

-- The carrier may live above Type 0; no universe lowering is required.
example (base : Theory) (E : Type u → Type u → Prop) :
    (Turing.Theory.Berkeley.Membership.withBerkeley base).AssignmentValid E ↔ base.AssignmentValid E ∧ ∃ omega delta, IsBerkeley E omega delta :=
  Turing.Theory.Berkeley.Membership.models_withBerkeley_iff (E := E) base ⟨PUnit.{u + 1}⟩
