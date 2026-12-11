module
import Turing.Theory.I3.ZF

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.ZFC Turing.Theory.I3.Axiom Turing.Theory.I3.Model
  Turing.Theory.ZF.Compatibility Turing.SetTheory.ClassModel

open Turing.Logic.Membership
open Turing.Theory.I3

example (p : Formula) : ZFI3Axiom p = (Turing.Theory.ZF.Axiom p ∨ p = i3Axiom) := rfl

example : Turing.Logic.FirstOrder.ZFI3Axiom = ZFI3Axiom := rfl

example {V : Type} (E : V → V → Prop) :
    ZFI3Model E ↔ Turing.Theory.ZF.Model E ∧ (∀ env, eval E i3Axiom env) := by
  rw [show ZFI3Model E = (withI3 Turing.Theory.ZF.Axiom).Models E from rfl,
    withI3, Theory.models_extend_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => h i3Axiom rfl, fun h _ hp => hp ▸ h⟩
