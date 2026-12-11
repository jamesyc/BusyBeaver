module
public import Turing.SetTheory.GateModel.Hull
public import Turing.SetTheory.Hulls.ScottHull
@[expose] public section

namespace Turing.GateModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

/-- Scott's definable hull construction realizes the shared hull interface
in every ZF model, without an object-theoretic Choice assumption. -/
theorem gateHull_of_ZF [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : GateHull V :=
  ⟨Turing.SetTheory.Hulls.binary_pointed_hull⟩

end Turing.GateModel
