module
public import Turing.Arithmetic.OmegaZFC
public import Turing.Calibration.Interpretation.Certificates
public import Turing.Calibration.Interpretation.TranslationSemantics
public import Turing.Calibration.Filters.FilterSatisfiability
public import Turing.Theory.I3.Calibration.ArithmeticConsequences
public import Turing.Theory.I3.OmegaCompleteness
public import Turing.Theory.I3.EquationalConsistency

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Calibration

open Turing.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open Turing.Logic.FirstOrder.Expanded

theorem source_reads_pa {φ : ArithmeticSentence} (pa : 𝗣𝗔 ⊢ φ) :
    Turing.Theory.I3.ZFCI3Provable (Turing.Logic.FirstOrder.readArithmetic φ) := by
  apply Turing.Theory.I3.provable_of_omega_models (Turing.Logic.FirstOrder.readArithmetic_closed φ)
  intro _ _ _ _ env D
  exact (Turing.Logic.FirstOrder.readArithmetic_eval D φ env).mpr (Theory.Proof.sound pa D.models_peano)

theorem graphTheory_proves_translation {φ : ArithmeticSentence}
    (source : Turing.Theory.I3.ZFCI3Provable (Turing.Logic.FirstOrder.readArithmetic φ)) :
    graphTheory ⊢ translatedSentence φ := by
  apply Theory.Proof.complete
  apply consequence_iff_eq.mpr
  intro A inhabited sourceGraph eq model
  let graphs := graphTheory_has_operations model
  letI : Tarski.Structure FilterLanguage A := Turing.FirstOrder.Relationalization.restoreStructure graphs
  letI : Tarski.Structure.Eq FilterLanguage A := Turing.FirstOrder.Relationalization.restoreStructure_eq graphs
  have restored : @Turing.FirstOrder.Relationalization.graphStructure FilterLanguage A (Turing.FirstOrder.Relationalization.restoreStructure graphs) = sourceGraph :=
    Turing.FirstOrder.Relationalization.restoreStructure_relational graphs
  obtain ⟨C,inhabited,sourceModel⟩ := source_model_of_filterTheory (filterTheory_of_graph model)
  let env := fun _ : Nat => Classical.choice inhabited
  have zfc := sourceModel.zfc
  obtain ⟨w,omega⟩ := zfc.zf.omega env
  let D : OmegaDomain (Turing.Logic.FirstOrder.Expanded.zfcExpansion zfc) inhabited := ⟨w,omega⟩
  obtain ⟨rep,_⟩ := C.asPoint_onto (env 0)
  obtain ⟨Γ,axioms,proof⟩ := source
  have reads : Turing.Logic.Membership.eval C.mem (Turing.Logic.FirstOrder.readArithmetic φ) env :=
    Turing.Logic.Membership.sound C.mem proof env (fun p hp => sourceModel p (axioms p hp) env)
  have truth := (Turing.Logic.FirstOrder.readArithmetic_eval D φ env).mp reads
  have checked := (translatedSentence_reads C D φ rep).mpr truth
  change @Semiformula.Evalb GraphLanguage A 0 (Turing.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)) ![] (translatedSentence φ) at checked
  rw [restored] at checked
  exact checked

theorem arithmeticTheory_absorb {φ : ArithmeticSentence}
    (proved : Turing.Theory.I3.ZFCI3Provable (Turing.Logic.FirstOrder.readArithmetic φ)) : arithmeticTheory ⊢ φ :=
  arithmeticTheory_admits (graphTheory_proves_translation proved)

theorem arithmeticTheory_extends_pa : 𝗣𝗔 ⪯ arithmeticTheory :=
  FFL.Entailment.weakerThan_iff.mpr fun pa => arithmeticTheory_absorb (source_reads_pa pa)

theorem arithmeticTheory_consistent (source : Turing.Theory.I3.ZFCI3Consistent) :
    FFL.Entailment.Consistent arithmeticTheory := by
  have unproved := equational_underivability_of_consistency source
  obtain ⟨A,nonempty,structure',equal,model⟩ :=
    satisfiable_iff_eq.mp (filter_satisfiable_of_underivability unproved)
  letI : Nonempty A := nonempty
  letI : Tarski.Structure FilterLanguage A := structure'
  letI : Tarski.Structure.Eq FilterLanguage A := equal
  letI : Tarski.Structure GraphLanguage A := Turing.FirstOrder.Relationalization.graphStructure (L := FilterLanguage)
  have typedModel : A↓[GraphLanguage] ⊧* graphTheory := graphTheory_of_filter model
  obtain ⟨C,inh,sourceModel⟩ := source_model_of_filterTheory model
  let env := fun _ : Nat => Classical.choice inh
  have zfc := sourceModel.zfc
  obtain ⟨w,omega⟩ := zfc.zf.omega env
  let D : OmegaDomain (Turing.Logic.FirstOrder.Expanded.zfcExpansion zfc) inh := ⟨w,omega⟩
  obtain ⟨rep,_⟩ := C.asPoint_onto (env 0)
  letI : D.Points↓[ℒₒᵣ] ⊧* arithmeticTheory := by
    apply (Turing.Arithmetic.Interpretation.Companion.presentation filterInterpretation graphTheory).models_iff D.Points |>.mpr
    apply models_theory_iff.mpr
    intro φ derived
    exact (translatedSentence_reads C D φ rep).mp (Theory.Proof.sound derived typedModel)
  exact FFL.FirstOrder.consistent_of_model arithmeticTheory D.Points

end Turing.Calibration
