module
public import Turing.Theory.ZF.Axioms
public import Turing.Logic.Membership.EqualityDerivations

/-! The deductive equality capability supplied by the selected ZF axiom package. -/
@[expose] public section
namespace Turing.Theory.ZF

open Turing.Logic.Membership

theorem equalityDerivations : Theory.EqualityDerivations Axiom :=
  .of_axioms (Or.inl (by simp [FixedAxiom])) (Or.inl (by simp [FixedAxiom]))
    (Or.inl (by simp [FixedAxiom])) (Or.inl (by simp [FixedAxiom]))

end Turing.Theory.ZF
