module
import Turing.Theory.I3.Model

set_option warningAsError true in
assert_not_imported Turing.Theory.I0 Turing.SetTheory.ClassModel

open Turing.Logic.FirstOrder

example {V : Type} {E : V → V → Prop} (inhabited : Nonempty V)
    (ordinary : ZFModel E) (embedding : Internal.HasI3 E) : ZFI3Model E :=
  (ZFI3Model.iff_zf_hasI3 inhabited).mpr ⟨ordinary, embedding⟩

example {V : Type} {E : V → V → Prop} (h : ZFCI3Model E) : ZFI3Model E :=
  h.toZFI3

open Turing.Logic.Membership in
example (futureAxioms : Theory) {V : Type} (E : V → V → Prop) :
    (Theory.extend ZFI3Axiom futureAxioms).Models E ↔ ZFI3Model E ∧ futureAxioms.Models E :=
  Theory.models_extend_iff _ _ E
