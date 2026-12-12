module
import Turing.Theory.I3.NamedModels

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.I0.ZF Turing.Theory.I0.ZFC Turing.SetTheory.Square.FromClassModel

open Turing.Logic.FirstOrder Turing.Theory.I3

example {V : Type} {E : V → V → Prop} (inhabited : Nonempty V)
    (ordinary : Turing.Theory.ZF.Model E) (embedding : Internal.HasI3 E) : ZFI3Model E :=
  (Membership.models_withI3_iff Turing.Theory.ZF.Axiom inhabited).mpr ⟨ordinary, embedding⟩

example {V : Type} {E : V → V → Prop} (h : ZFCI3Model E) : ZFI3Model E :=
  h.toZFI3

open Turing.Logic.Membership in
example (futureAxioms : Theory) {V : Type} (E : V → V → Prop) :
    Theory.AssignmentValid (Turing.Logic.AxiomSet.extend ZFI3Axiom futureAxioms) E ↔ ZFI3Model E ∧ futureAxioms.AssignmentValid E :=
  Theory.assignmentValid_extend_iff _ _ E
