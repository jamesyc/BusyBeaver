module
public import Turing.Arithmetic.OmegaZFC
public import Turing.Arithmetic.OmegaPeano
public import Turing.Theory.I3.Completeness

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder
open Turing.Logic.FirstOrder.Expanded (OmegaDomain)

/-- Prove a closed sentence by working in the internal naturals of each
source model. The domain supplied to the caller may be nonstandard. -/
theorem provable_of_omega_models {H : Formula} (closed : Closed H)
    (valid : ∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : ZFCI3Model E)
      (env : Nat → V), OmegaDomain (Turing.Logic.FirstOrder.Expanded.zfcExpansion model.zfc) inhabited →
      eval E H env) : ZFCI3Provable H := by
  apply zfci3_complete closed
  intro V E inhabited model env
  obtain ⟨w, omega⟩ := model.zfc.zf.omega env
  exact valid V E inhabited model env ⟨w, omega⟩

end Turing.Theory.I3
