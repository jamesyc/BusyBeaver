module
public import Turing.Arithmetic.Interpretation.AxStep
public import Turing.FirstOrder.MembershipLanguage
@[expose] public section

namespace Turing.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

instance {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    Turing.Arithmetic.Interpretation.RelationalLanguage ℒₛₑₜ V where
  noFunc := Turing.FirstOrder.MembershipLanguage.set_no_func

end Turing.Internal
