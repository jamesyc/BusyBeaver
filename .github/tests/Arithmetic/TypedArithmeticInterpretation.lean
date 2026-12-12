module
import Turing.Arithmetic.Interpretation.StandardSyntax
import Turing.Arithmetic.Interpretation.Typed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.Interpretation

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [Turing.FirstOrder.RelationalLanguage Target V]

example (ι : Interp Target) (e : FirstOrder.Semiterm Target ℕ 0)
    (p : FirstOrder.Semiformula ℒₒᵣ ℕ 0) :
    (jt ι (⌜e⌝ : Bootstrapping.Term V Target) (⌜p⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0)).val =
      (⌜Jx ι e p⌝ : V) := by
  rw [jt_val]
  exact (quote_Jx ι p e).symm
