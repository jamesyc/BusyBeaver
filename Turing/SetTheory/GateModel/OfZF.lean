module
public import Turing.SetTheory.GateModel.Hull
public import Turing.SetTheory.Hulls.ScottHull
@[expose] public section

namespace Turing.GateModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

/-- Pointed hulls supply an unpointed hull without choosing a witness in
every fiber. A single initial witness suffices when the fiber is inhabited. -/
theorem GateHull.witnessHull [GateHull V] (R : V → V → Prop)
    (definable : ℒₛₑₜ-relation R) (u : V) : ∃ C, WitnessHull R u C := by
  classical
  by_cases h : ∃ v, R u v
  · obtain ⟨v, hv⟩ := h
    obtain ⟨C, start, closed⟩ := GateHull.hull R definable u v
    exact ⟨C, fun _ => ⟨v, start hv, hv⟩, closed⟩
  · obtain ⟨C, _, closed⟩ := GateHull.hull R definable u u
    exact ⟨C, fun w => (h w).elim, closed⟩

/-- Scott's definable hull construction realizes the shared hull interface
in every ZF model, without an object-theoretic Choice assumption. -/
theorem gateHull_of_ZF [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : GateHull V :=
  ⟨Turing.SetTheory.Hulls.binary_pointed_hull⟩

end Turing.GateModel
