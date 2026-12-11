module
import Turing.Calculus.CGB2.BeforeAX.Internal.Compiler

open FirstOrder FirstOrder.Language Turing.Arithmetic.Model
open Turing.Calculus.CGB2.BeforeAX Turing.Calculus.CGB2.BeforeAX.Internal

noncomputable example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :
    Internal.Reset (⟨[zeroA A, zeroA A]⟩ : ExtraAxioms A) :=
  Internal.Reset.ofSuffix hPA [] (zeroA A) (zeroA A) rfl (zero_ne_imp hPA _ _)

example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) (a b c d e : A) :
    Internal.Compiles (⟨[a, b, c, d, e]⟩ : ExtraAxioms A) e :=
  Internal.compiles_axiom hPA (by simp)

example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {t x w d h tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome (⟨[]⟩ : ExtraAxioms A) tail ⟨t, w, zeroA A, x⟩ finish) :
    TailOutcome (⟨[]⟩ : ExtraAxioms A) (Internal.popWord ⟨[]⟩ tail)
      ⟨t, pairC A x w, d, h⟩ finish :=
  popWord_runs hPA rest
