module
import Turing.Theory.I3.ZFC

open Turing.Logic.Membership
open Turing.Theory.ZF

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.ZF Turing.Theory.I3.NamedModels Turing.Theory.I3.Model
  Turing.SetTheory.Axioms.Semantics Turing.SetTheory.Square.FromClassModel

open Turing.Logic.Membership (Formula choiceAxiom)
open Turing.Theory.I3

example (p : Formula) :
    ZFCI3Axiom p = (Turing.Theory.ZF.Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom) := by
  simp only [ZFCI3Axiom, Membership.withI3, Turing.Logic.AxiomSet.adjoin, Turing.Logic.AxiomSet.extend, or_assoc]

example : Turing.Theory.I3.ZFCI3Axiom = ZFCI3Axiom := rfl
