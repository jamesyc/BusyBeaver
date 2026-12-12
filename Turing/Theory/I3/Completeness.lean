module
public import Turing.Theory.ZF.SchemaScope
public import Turing.Logic.Completeness
public import Turing.Theory.I3.NamedModels

open Turing.SetTheory.Axioms

open Turing.Logic.Membership

/-! Completeness and countable model existence for ZFC + I3. -/

@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder
open Turing.Theory.ZF (FixedAxiom fixed_closed)
open Turing.SetTheory.Axioms (separation_closed replacement_closed)

theorem zfci3_closed {p : Formula} (h : ZFCI3Axiom p) : Closed p :=
  (Turing.Logic.AxiomSet.forall_adjoin_iff _ _ Closed).mpr
    ⟨(Turing.Logic.AxiomSet.forall_adjoin_iff _ _ Closed).mpr
      ⟨fun _ member => member.closed, choice_closed⟩, i3_closed⟩ p h

theorem zfci3_equalityDerivations : Theory.EqualityDerivations ZFCI3Axiom :=
  Theory.EqualityDerivations.of_axioms
    (Turing.Logic.AxiomSet.mem_adjoin_base (Turing.Logic.AxiomSet.mem_adjoin_base
      (Or.inl (by simp [FixedAxiom]))))
    (Turing.Logic.AxiomSet.mem_adjoin_base (Turing.Logic.AxiomSet.mem_adjoin_base
      (Or.inl (by simp [FixedAxiom]))))
    (Turing.Logic.AxiomSet.mem_adjoin_base (Turing.Logic.AxiomSet.mem_adjoin_base
      (Or.inl (by simp [FixedAxiom]))))
    (Turing.Logic.AxiomSet.mem_adjoin_base (Turing.Logic.AxiomSet.mem_adjoin_base
      (Or.inl (by simp [FixedAxiom]))))

theorem countable_zfci3_model_of_consistency (h : ZFCI3Consistent) :
    ∃ (V : Type) (E : V → V → Prop), Nonempty (Expanded.Listing V) ∧ ZFCI3Model E :=
  Theory.countable_model_of_consistency ZFCI3Axiom h (fun _ => zfci3_closed) zfci3_equalityDerivations

/-- A closed sentence valid in every ZFC + I3 model is provable. -/
theorem zfci3_complete {p : Formula} (closed : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), Nonempty V → ZFCI3Model E →
      ∀ env : Nat → V, eval E p env) : ZFCI3Provable p :=
  Theory.complete ZFCI3Axiom (fun _ => zfci3_closed) zfci3_equalityDerivations closed valid

end Turing.Theory.I3
