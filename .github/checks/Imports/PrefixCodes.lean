module
import Turing.SetTheory.Choice.FoundationPrefixCodes

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.SetTheory.ZF.ZF Turing.Theory.I0.ZF Turing.Theory.I0.ZFC

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.SetTheory.Choice

example {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s t : V} [IsFunction s] [IsFunction t]
    (sn : domain s ∈ (ω : V)) (tn : domain t ∈ (ω : V)) :
    prefixCode s ∈ prefixCode t ↔ ∃ i ∈ domain t, s = restrict t i :=
  prefixCode_mem sn tn
