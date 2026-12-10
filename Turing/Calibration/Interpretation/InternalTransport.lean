module
public import Turing.Calibration.Interpretation.Certificates
public import Turing.Arithmetic.Interpretation.CompanionTransport
@[expose] public section

namespace Turing.Calibration

open Turing.Equations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Arithmetic.Interpretation

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem insert_formulaSet {p gamma : M} (pFormula : IsFormula GraphLanguage p)
    (context : IsFormulaSet GraphLanguage gamma) : IsFormulaSet GraphLanguage (insert p gamma) := by
  intro q member
  rcases mem_bitInsert_iff.mp member with rfl | rest
  · exact pFormula
  · exact context q rest

theorem derive_verums {gamma : M} (context : IsFormulaSet GraphLanguage gamma) (n : M) :
    Derivable graphTheory (insert (qqVerums n) gamma) :=
  Companion.derive_verums context n

theorem graphAxiomStep [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : AxStep filterInterpretation arithmeticTheory graphTheory M :=
  Companion.axiomStep filterInterpretation

theorem marker_internal :
    (^∃ (markAt filterInterpretation (^#0 : M))) ∈ graphTheory.Δ₁Class := by
  have included : markerExists ∈ graphTheory := Or.inr List.mem_cons_self
  have quotes : (⌜markerExists⌝ : M) = ^∃ (markAt filterInterpretation (^#0 : M)) := by
    simp [markerExists,filterInterpretation,markAt,tq_eq,Sentence.quote_verum]
  rw [← quotes]
  simpa using included

theorem graph_refutation_of_arithmetic [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (templates : InterpFacts filterInterpretation graphTheory)
    (arithmeticRefutation : Bootstrapping.Provable arithmeticTheory (^⊥ : M)) :
    Bootstrapping.Provable graphTheory (^⊥ : M) :=
  refutation_of_interpretation filterInterpretation arithmeticTheory templates graphAxiomStep marker_internal arithmeticRefutation

end Turing.Calibration
