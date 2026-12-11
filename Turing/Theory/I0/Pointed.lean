module
public import Turing.Theory.I0.Extension
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Turing.SetTheory.Choice.PointedSentence

/-! The proper-ultrapower axiom over ZF with pointed ω-dependent choice. -/
@[expose] public section

namespace Turing.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.SetTheory.Choice

def zfPointedDCI0 : SetTheory := withI0 (withPointedDC 𝗭𝗙)

theorem models_zfPointedDCI0_iff {V : Type*} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* zfPointedDCI0 ↔
      ∃ zf : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf; PointedDC V ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence := by
  change V↓[ℒₛₑₜ] ⊧* withI0 (withPointedDC 𝗭𝗙) ↔ _
  rw [models_withI0_iff]
  constructor
  · rintro ⟨base, i0⟩
    have zf : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun p hp => base.models_set (.inl hp)⟩
    letI := zf
    exact ⟨zf, ((models_withPointedDC_iff 𝗭𝗙).mp base).2, i0⟩
  · rintro ⟨zf, dc, i0⟩
    letI := zf
    exact ⟨(models_withPointedDC_iff 𝗭𝗙).mpr ⟨zf, dc⟩, i0⟩

end Turing.Theory.I0
