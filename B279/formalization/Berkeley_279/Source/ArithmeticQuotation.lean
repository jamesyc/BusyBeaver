module
public import Berkeley_279.Search.ArithmeticEmitter

@[expose] public section

namespace Berkeley_279.Source
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
open Turing.Calculus.CGB2.Emitter

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The exact first literal axiom never triggers the reset macro's MP branch,
also in nonstandard PA models. Quotation avoids evaluating its large code. -/
theorem first_noncollisionA :
    (extraAxiomsA (A := A)).first ≠ cISwA A extraAxiomsA.second (zeroA A) := by
  change (Formula.expr axiom1).evalA (fun _ => zeroA A) ≠
    cISwA A ((Formula.expr axiom2).evalA (fun _ => zeroA A)) (ofNatA A 0)
  rw [evalA_formula_ofNat hPA, evalA_formula_ofNat hPA, implication_ofNat hPA]
  exact fun same => first_noncollision (pa_ofNat_inj hPA same)

end Berkeley_279.Source
