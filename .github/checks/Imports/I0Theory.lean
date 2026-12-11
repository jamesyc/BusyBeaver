module
import Turing.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.Theory.I0

example : i0SetAxiom ∈ zfcI0 := .inr rfl
example : 𝗭𝗙 ⪯ zfcI0 := inferInstance

example (sentence : SetTheorySentence) (member : sentence ∈ 𝗭𝗙) :
    sentence ∈ zfI0 := .inl member

example : i0SetAxiom ∈ zfI0 := .inr rfl

example {V : Type} [SetStructure V] [Nonempty V]
    (base : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (embedding : V↓[ℒₛₑₜ] ⊧ i0SetAxiom) :
    V↓[ℒₛₑₜ] ⊧* zfI0 :=
  (models_withI0_iff 𝗭𝗙).mpr ⟨base, embedding⟩
