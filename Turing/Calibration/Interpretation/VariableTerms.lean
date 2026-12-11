module
public import Turing.Calibration.Interpretation.RelationalLanguage
public import Turing.FirstOrder.RelationalTerms
@[expose] public section

namespace Turing.Calibration

open Turing.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem graph_term_cases {n t : M} :
    IsSemiterm GraphLanguage n t ↔ (∃ i < n, t = ^#i) ∨ ∃ i, t = ^&i :=
  Turing.RelationalTerms.term_cases (fun _ _ => graphLanguage_no_function)

end Turing.Calibration
