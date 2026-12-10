module
public import Turing.Theory.I0.Axiom

/-! Adjoin the proper-ultrapower I₀ sentence to a Foundation set theory. -/
@[expose] public section

namespace Turing.Theory.I0

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory

def withI0 (base : SetTheory) : SetTheory := base ∪ {i0SetAxiom}

def zfI0 : SetTheory := withI0 𝗭𝗙

def zfcI0 : SetTheory := withI0 𝗭𝗙𝗖

theorem models_withI0_iff {V : Type} [SetStructure V] [Nonempty V] (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* withI0 base ↔ V↓[ℒₛₑₜ] ⊧* base ∧ V↓[ℒₛₑₜ] ⊧ i0SetAxiom :=
  Semantics.ModelsSet.union_iff.trans (and_congr Iff.rfl Semantics.ModelsSet.singleton_iff)

instance : 𝗭𝗙 ⪯ zfcI0 := Entailment.WeakerThan.ofSubset fun _ h => .inl (.inl h)

instance : 𝗘𝗤 ℒₛₑₜ ⪯ zfcI0 := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

end Turing.Theory.I0
