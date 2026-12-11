module
public import Turing.Theory.I3.ArithmeticSentences
public import Turing.Arithmetic.OmegaReading
public import Turing.Theory.I3.Calibration.Refutation
public import Turing.Logic.Refutation

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Calculus.RelationEquations Turing.Logic.FirstOrder
open Turing.Calibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

/-- Acceptance of a closed arithmetic sentence upon collapse of the coded
ground algebra in any PA model. -/
def CollapseForces (φ : ArithmeticSentence) : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    (TermWords.stagedAlgebra (M := M)).constant .D = TermWords.stagedAlgebra.constant .J →
    φ.Evalb (![] : Fin 0 → M)

/-- A collapse forcing the arithmetic reading of H suffices for the
internal implication ¬H → Con(T). -/
theorem consistency_implication_of_collapse {H : Turing.Logic.Membership.Formula} {φ : ArithmeticSentence}
    (reading : ReadsOnOmega H φ) (forces : CollapseForces φ) :
    ZFCI3Provable (.imp (Neg H) (readArithmetic arithmeticTheory.standardProvability.con)) := by
  apply provable_of_omega_models (H := .imp (Neg H) _)
    ⟨⟨reading.closed, trivial⟩, readArithmetic_closed _⟩
  intro V E inhabited model env D absent
  let : D.Points↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano
  apply (readArithmetic_eval D _ env).mpr
  apply Turing.Logic.models_consistency_of_refutation_implies arithmeticTheory _ absent
  intro refutation
  apply (reading.reads V E inhabited model env D).mpr
  apply forces D.Points
  exact Classical.byContradiction fun distinct => model_distinction_excludes_refutation D distinct refutation

theorem unprovable_neg_of_consistency_implication {H : Turing.Logic.Membership.Formula}
    (internal : ZFCI3Provable (.imp (Neg H) (readArithmetic arithmeticTheory.standardProvability.con)))
    (consistent : ZFCI3Consistent) : ¬ZFCI3Provable (Neg H) := by
  let : 𝗜𝚺₁ ⪯ arithmeticTheory :=
    WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance arithmeticTheory_extends_pa
  let : Consistent arithmeticTheory := arithmeticTheory_consistent consistent
  have rule : Turing.Logic.Membership.Theory.Derives ZFCI3Axiom
      (.imp (Neg H) (readArithmetic arithmeticTheory.standardProvability.con)) := internal
  exact Turing.Logic.unprovable_of_consistency_transfer arithmeticTheory
    (fun proof => arithmeticTheory_absorb (rule.app proof))

end Turing.Theory.I3
