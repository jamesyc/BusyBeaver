module
public import I0469.InternalForcingArithmetic

@[expose] public section
namespace PalomarI0469.HereditaryReader
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic I0451.Omega ZF207.Internal.Arith ZF207.OmegaInterpretation
open NativeInternalLogic (searchedTheory)

/-- Enumerate the searched theory's proofs of arithmetic sentences,
using the explicit hereditary reading of each input formula. -/
noncomputable def enumeration : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∃ q, !codeGraph q p ∧ !(provable searchedTheory) q”

def companion : ArithmeticTheory := UniformCraig.theory ℒₒᵣ enumeration
noncomputable instance : companion.Δ₁ := UniformCraig.theory_delta _ _

theorem enumeration_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : M) :
    enumeration.val.Evalb ![p] ↔ Bootstrapping.Provable searchedTheory (kax reader p) := by
  simp [enumeration,codeGraph_defined.iff,Provable.defined.iff]

theorem companion_proves {σ : ArithmeticSentence} (proof : searchedTheory ⊢ sentence σ) :
    companion ⊢ σ := by
  have coded := internalize_provability (V := Nat) proof
  rw [quote_sentence] at coded
  have closed : shift ℒₒᵣ (⌜σ⌝ : Nat) = ⌜σ⌝ := by
    rw [Sentence.quote_def, ← Semiformula.quote_shift]
    simp
  obtain ⟨s,cert⟩ := (UniformCraig.witness_spec enumeration _).mp ((enumeration_eval _).mpr coded)
  have admitted : σ.padding s ∈ companion := by
    change UniformCraig.Axiom ℒₒᵣ enumeration (⌜σ.padding s⌝ : Nat)
    rw [Bootstrapping.Sentence.quote_padding]
    exact UniformCraig.padded _ (Sentence.quote_isSemiformula₀ σ) closed (by simpa using cert)
  exact K_left (by_axm admitted)

instance : 𝗣𝗔 ⪯ companion := WeakerThan.ofAxm! fun ax =>
  companion_proves (proof_of_rank (WeakerThan.pbl (𝓢 := (𝗭𝗙 : SetTheory)) (pa_proof_to_zf (by_axm ax))))

theorem compile {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable companion (^⊥ : V)) : Bootstrapping.Provable searchedTheory (^⊥ : V) :=
  ConsistencyProofTransport.refutation reader facts inhabited_marker
    (ExplicitTarget.uniform_axiom_translation reader enumeration (fun p _ _ => (enumeration_eval p).mp)) proof

theorem pa_calibration : 𝗣𝗔 ⊢ (∼arithmeticHalting.val) 🡒 companion.consistent.val :=
  C_trans ArithmeticMachine.pa_nonhalting_implies_searched_consistency
    (ConsistencyProofTransport.pa_transfer_of_refutations (fun _ _ _ => compile))

-- Rewriting the projections keeps independent kernels from expanding the whole proof predicate.
private theorem standard_consistency_eq (T : ArithmeticTheory) [T.Δ₁] :
    T.consistent.val = T.standardProvability.con := by
  rw [Theory.consistent, Bounding.HierarchySymbol.Semiformula.val_mkPi,
    ProvabilityAbstraction.Provability.con, Arithmetic.standardProvability_def]

/-- Gödel II in the literal search's own arithmetic companion. This
direction uses no consistency translation for forcing extensions. -/
theorem rank_no_nonhalting_proof (consistent : Consistent RankChoiceTheory.theory) :
    RankChoiceTheory.theory ⊬ ∼setHalting := by
  let : 𝗜𝚺₁ ⪯ companion := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) inferInstance
  let : 𝗣𝗔⁻ ⪯ companion := WeakerThan.trans (inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁) inferInstance
  have native := NativeFoundation.searched_consistent_iff_rank_choice.mpr consistent
  let : Consistent companion := consistent_iff_unprovable_bot.mpr fun bot => by
    have coded : Bootstrapping.Provable companion (^⊥ : Nat) := by
      simpa only [FirstOrder.Sentence.quote_falsum] using internalize_provability (V := Nat) bot
    have actual : searchedTheory ⊢ (⊥ : SetTheorySentence) := Bootstrapping.Provable.sound
      (by simpa only [FirstOrder.Sentence.quote_falsum] using compile coded)
    exact consistent_iff_unprovable_bot.mp native actual
  intro proof
  have negated : arithmeticTranslation.translate (∼arithmeticHalting.val) = ∼setHalting :=
    (arithmeticTranslation.translate : ArithmeticSentence →ˡᶜ SetTheorySentence).map_neg' _
  have arithmetic := companion_proves (proof_of_rank (negated.symm ▸ proof))
  have calibration : 𝗣𝗔 ⊢ (∼arithmeticHalting.val) 🡒 companion.standardProvability.con := by
    rw [← standard_consistency_eq companion]
    exact pa_calibration
  exact ProvabilityAbstraction.con_unprovable (𝔅 := companion.standardProvability)
    (WeakerThan.pbl calibration ⨀ arithmetic)

end PalomarI0469.HereditaryReader
