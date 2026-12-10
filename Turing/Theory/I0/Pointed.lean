module
public import Turing.Theory.I0
public import Turing.SetTheory.Choice.PointedSentence

/-! The proper-ultrapower axiom over ZF with pointed ω-dependent choice. -/
@[expose] public section

namespace Turing.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.SetTheory.Choice

def zfPointedDCI0 : SetTheory := withI0 zfPointedDC

theorem models_zfPointedDCI0_iff {V : Type} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* zfPointedDCI0 ↔
      ∃ zf : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf; PointedDC V ∧ V↓[ℒₛₑₜ] ⊧ i0SetAxiom := by
  change V↓[ℒₛₑₜ] ⊧* withI0 zfPointedDC ↔ _
  rw [models_withI0_iff, models_zfPointedDC_iff]
  exact ⟨fun ⟨⟨zf, dc⟩, i0⟩ => ⟨zf, dc, i0⟩,
    fun ⟨zf, dc, i0⟩ => ⟨⟨zf, dc⟩, i0⟩⟩

end Turing.Theory.I0
