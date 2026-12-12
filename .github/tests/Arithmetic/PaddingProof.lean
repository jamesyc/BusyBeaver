module
import Turing.Arithmetic.Presentation.PaddingProof


set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.Independence.Theory.Refutation
  Turing.Calculus.SevenHead.Internal.Derivation Turing.Calculus.CGB2.Certificates.Theory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

example {L : Language} [L.Encodable] [L.LORDefinable] {U : Theory L} [U.Δ₁]
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {s : V} (context : IsFormulaSet L s) (n : V) :
    Derivable U (insert (qqVerums n) s) :=
  Turing.Arithmetic.Padding.derivable_verums context n
