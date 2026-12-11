module
import Turing.Arithmetic.CodeFunction


set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.Independence.Theory.Craig
  Turing.Calculus.SevenHead.Internal.Tait.Instance Turing.Calculus.CGB2.Certificates.Theory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Turing.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (f : CodeFunction) (x : V) :
    (CodeFunction.comp CodeFunction.identity f).f V x = f.f V x := rfl
