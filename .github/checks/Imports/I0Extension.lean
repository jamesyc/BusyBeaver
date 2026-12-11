module
import Turing.Theory.I0.Extension

set_option warningAsError true in
assert_not_imported Turing.Theory.I0.ZF Turing.Theory.I0.ZFC
  Foundation.FirstOrder.SetTheory.ZF.Basic Foundation.FirstOrder.SetTheory.ZF.Model
  Foundation.FirstOrder.SetTheory.ZF.ZF

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.Theory.I0

example (base : SetTheory) : properUltrapowerSentence ∈ Turing.Theory.I0.Foundation.withI0 base := .inr rfl

example (base : SetTheory) {V : Type*} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* Turing.Theory.I0.Foundation.withI0 base ↔
      V↓[ℒₛₑₜ] ⊧* base ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence :=
  Turing.Theory.I0.Foundation.models_withI0_iff base
