module
public import I0469.ArithmeticEffectiveBridge
public import I0469.EffectiveTarget
public import Internal.Arith.Closing

@[expose] public section
namespace PalomarI0469.ConsistencyProofTransport

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZF207.Internal.Arith
open NativeInternalLogic (searchedTheory)
open EffectiveTarget (arithmeticTheory consistencySentence)

private theorem mark_quoted (ι : Interp) {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    markAt ι (^#0 : V) = (⌜ι.mark⌝ : V) := by
  have marked : IsSemiformula ℒₛₑₜ 1 (tq ι.mark : V) := by
    simpa only [Nat.cast_one] using tq_semiformula (V := V) ι.mark
  have vars : IsSemitermVec ℒₛₑₜ 1 1 (^#0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]
    simp
  unfold markAt
  rw [subst_eq_self marked vars (fun i inside => by
    rcases lt_one_iff_eq_zero.mp inside with rfl
    simp)]
  exact tq_eq _

/-- Compile an internally coded target refutation from its axiom translations.
The mark need only be provably inhabited in the searched theory. -/
theorem refutation {T : ArithmeticTheory} [T.Δ₁] {U : Theory ℒₛₑₜ} [U.Δ₁] (ι : Interp) (facts : InterpFacts ι U)
    (inhabited : U ⊢ ∃¹ ι.mark)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (axioms : AxStep ι T U V)
    (proof : Bootstrapping.Provable T (^⊥ : V)) :
    Bootstrapping.Provable U (^⊥ : V) := by
  obtain ⟨x, failed⟩ := stage_one T facts axioms proof
  have denied := mark_descend ι x failed
  have wf : IsSemiformula ℒₛₑₜ 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have allDenied : Derivable U
      (insert (^∀ (Bootstrapping.neg ℒₛₑₜ (markAt ι (^#0 : V)))) (0 : V)) :=
    Derivable.all (IsSemiformula.neg_iff.mpr wf) (by simpa [markAt_free, setShift_zero] using denied)
  have marked := internal_provable_iff_internal_derivable.mp (internalize_provability (V := V) inhabited)
  have witness : Derivable U (insert (^∃ (markAt ι (^#0 : V))) (0 : V)) := by
    simpa [mark_quoted, FirstOrder.Sentence.quote_ex, emptyset_def] using marked
  have contradiction : Derivable U (0 : V) :=
    Derivable.cut (^∀ (Bootstrapping.neg ℒₛₑₜ (markAt ι (^#0 : V))))
      (by simpa using allDenied) (by simpa [wf.isUFormula] using witness)
  exact internal_provable_iff_internal_derivable.mpr
    (Derivable.wk (singleton_formulaSet (by simp)) (fun y hy => by simp at hy) contradiction)

theorem pa_transfer_of_refutations {T : ArithmeticTheory} [T.Δ₁]
    (compile : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      Bootstrapping.Provable T (^⊥ : V) → Bootstrapping.Provable searchedTheory (^⊥ : V)) :
    𝗣𝗔 ⊢ searchedTheory.consistent.val 🡒 T.consistent.val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro V _ _
  have implication : searchedTheory.Consistent V → T.Consistent V := by
    simpa only [Theory.Consistent, FirstOrder.Sentence.quote_falsum] using mt (compile V)
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_imply,
    LogicalConnective.Prop.arrow_eq, ← Semiformula.Evalb.eq_1, consistent.defined] using implication

/-- PA proves the consistency implication when the effective interpretation
translates each target axiom in every model of PA. -/
theorem pa_transfer {T : ArithmeticTheory} [T.Δ₁] (ι : Interp) (facts : InterpFacts ι searchedTheory)
    (inhabited : searchedTheory ⊢ ∃¹ ι.mark)
    (axioms : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      AxStep ι T searchedTheory V) :
    𝗣𝗔 ⊢ searchedTheory.consistent.val 🡒 T.consistent.val :=
  pa_transfer_of_refutations fun V _ _ => refutation ι facts inhabited (axioms V)

theorem transport (ι : Interp) (facts : InterpFacts ι searchedTheory)
    (inhabited : searchedTheory ⊢ ∃¹ ι.mark)
    (axioms : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      AxStep ι arithmeticTheory searchedTheory V) :
    I0451.Omega.arithmeticConsequences I0Theory.zfcI0 ⊢ searchedTheory.consistent.val 🡒 consistencySentence :=
  WeakerThan.pbl (pa_transfer ι facts inhabited axioms)

end PalomarI0469.ConsistencyProofTransport
