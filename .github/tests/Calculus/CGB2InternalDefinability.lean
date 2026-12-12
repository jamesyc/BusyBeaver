module
import Turing.Calculus.CGB2.BeforeAX.Internal.Definability

set_option warningAsError true in
assert_not_imported Turing.Calculus.CGB2.BeforeAX.Internal.Compiler
  Turing.Calculus.CGB2.BeforeAX.Internal.Scheduler

open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.FirstOrder
open Turing.Calculus.CGB2 Turing.Calculus.CGB2.BeforeAX Turing.Calculus.CGB2.BeforeAX.Internal

universe u
example {A : Type u} [L_arith.Structure A] (hPA : A ⊨ PA)
    (E : AxiomPrefix A) {n : Nat} {memory : (Fin n → A) → A}
    (defined : FiniteDefinableFunction L_arith A memory) :
    FiniteDefinableFunction L_arith A (fun args =>
      encodeMemory A ((prepare (arithmeticOperations A)) E (decodeMemory A (memory args)))) :=
  prepend_defined hPA E defined
