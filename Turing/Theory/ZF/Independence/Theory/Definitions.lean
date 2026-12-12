module
public import Turing.Theory.ZF.Independence.Theory.Craig
public import Turing.FirstOrder.MembershipLanguage
public import Turing.Arithmetic.Interpretation.AxStep
public import Turing.Arithmetic.Interpretation.CodeFunction
public import Turing.Arithmetic.Interpretation.Marker

@[expose] public section
/-! # The theories `T` and `U`

* `T ι` (arithmetic): axioms `σ ⋏ ⊤ⁿ` where `n` is a C-trace of `chiS 0 (kax σ)`, i.e. of the
  translation of `∀e (Mark e → Ĵσ)`.
* `U ι` (set language): axioms `θ ⋏ ⊤ⁿ` where `n` is a C-trace of `chiS 0 θ` (everything C
  proves, Craig-padded).

Both are Δ1 by `craigTheory_delta1`. -/
namespace Turing.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Arithmetic.Interpretation

variable (ι : Interp ℒₛₑₜ)

/-- The arithmetic theory: Craig-padded sentences whose marker translation C proves. -/
noncomputable def theoryT : ArithmeticTheory := craigTheory ℒₒᵣ (Turing.Arithmetic.Interpretation.codeFunction ι)

noncomputable instance theoryT_delta1 : (theoryT ι).Δ₁ := craigTheory_delta1 ℒₒᵣ (Turing.Arithmetic.Interpretation.codeFunction ι)

/-- The set-language theory: Craig-padded C-theorems. -/
noncomputable def theoryU : Theory ℒₛₑₜ := craigTheory ℒₛₑₜ Turing.Arithmetic.CodeFunction.identity

noncomputable instance theoryU_delta1 : theoryU.Δ₁ := craigTheory_delta1 ℒₛₑₜ Turing.Arithmetic.CodeFunction.identity

end Turing.Halting
