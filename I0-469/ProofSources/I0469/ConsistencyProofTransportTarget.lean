module
public import I0469.ConsistencyProofTransportSet
public import I0469.ConsistencyProofTransport

@[expose] public section
namespace PalomarI0469.ExplicitTarget
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic I0451.Omega ZF207.Internal.Arith ZF207.OmegaInterpretation

theorem enumeration_proofs {L : Language} [L.Encodable] [L.LORDefinable] [L.DecidableEq]
    (T : Theory L) (enum : 𝚺ᴬ₁.Semisentence 1)
    (exact_enum : ∀ σ : Sentence L, enum.val.Evalb ![(⌜σ⌝ : Nat)] ↔ σ ∈ T) (σ : Sentence L) :
    UniformCraig.theory L enum ⊢ σ ↔ T ⊢ σ := by
  let C := UniformCraig.theory L enum
  have down : C ⪯ T := WeakerThan.ofAxm! fun {ψ} h => by
    obtain ⟨p, _, n, _, coded, shape, closed, _, cert⟩ := h
    obtain ⟨f, rfl⟩ := shape.sound
    obtain ⟨φ, rfl⟩ := UniformCraig.fixed_proposition_is_sentence L closed
    have base : T ⊢ φ := by_axm ((exact_enum φ).mp ((UniformCraig.witness_spec enum _).mpr ⟨n, cert⟩))
    have same : ψ = φ.padding n := Sentence.quote_inj_iff.mp
      (coded.trans (by simpa only [FirstOrder.Sentence.quote_def, natCast_nat] using (Bootstrapping.Sentence.quote_padding (V := Nat) φ n).symm))
    rw [same]
    exact mdp (C_of_E_mpr (Entailment.padding_iff φ n)) base
  have up : T ⪯ C := WeakerThan.ofAxm! fun {φ} h => by
    have closed : shift L (⌜φ⌝ : Nat) = ⌜φ⌝ := by
      rw [Sentence.quote_def, ← Semiformula.quote_shift]
      simp
    obtain ⟨n, cert⟩ := (UniformCraig.witness_spec enum _).mp ((exact_enum φ).mpr h)
    have padded : φ.padding n ∈ C := by
      change UniformCraig.Axiom L enum (⌜φ.padding n⌝ : Nat)
      rw [Bootstrapping.Sentence.quote_padding]
      exact UniformCraig.padded L (Sentence.quote_isSemiformula₀ φ) closed (by simpa using cert)
    exact K_left (by_axm padded)
  constructor
  · intro proof
    exact down.subset proof
  · intro proof
    exact up.subset proof

def setTheory : SetTheory := UniformCraig.theory ℒₛₑₜ setEnumeration
noncomputable instance : setTheory.Δ₁ := UniformCraig.theory_delta _ _

theorem set_proofs (σ : SetTheorySentence) : setTheory ⊢ σ ↔ I0Theory.zfcI0 ⊢ σ := by
  rw [EffectiveTarget.zfcI0_axioms]
  exact (enumeration_proofs parameterizedTarget setEnumeration setEnumeration_exact σ).trans
    (parameterizedExtension_equivalent _ σ)

noncomputable def arithmeticEnumeration : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∃ q, !omegaReaderCodeDef q p ∧ !(provable setTheory) q”

def arithmeticTheory : ArithmeticTheory := UniformCraig.theory ℒₒᵣ arithmeticEnumeration
noncomputable instance : arithmeticTheory.Δ₁ := UniformCraig.theory_delta _ _

/-- The arithmetic axiom checker accepts a witnessed set-theoretic proof of
the omega translation. Both code predicates are fixed across models. -/
theorem arithmeticEnumeration_eval {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    arithmeticEnumeration.val.Evalb ![p] ↔ Bootstrapping.Provable setTheory (kax omegaReader p) := by
  simp [arithmeticEnumeration, omegaReaderCode_defines.iff, Provable.defined.iff]

theorem arithmetic_proofs (σ : ArithmeticSentence) :
    arithmeticTheory ⊢ σ ↔ arithmeticConsequences I0Theory.zfcI0 ⊢ σ := by
  apply enumeration_proofs
  intro φ
  rw [arithmeticEnumeration_eval, ← quote_readArithmetic, provable_iff_provable]
  change UniformCraig.theory ℒₛₑₜ setEnumeration ⊢ readArithmetic φ ↔ _
  apply (enumeration_proofs parameterizedTarget setEnumeration setEnumeration_exact _).trans
  change parameterizedTarget ⊢ readArithmetic φ ↔ I0Theory.zfcI0 ⊢ arithmeticTranslation.translate φ
  rw [EffectiveTarget.zfcI0_axioms]
  exact arithmeticalProof_exact _ φ

instance : 𝗣𝗔 ⪯ arithmeticTheory :=
  WeakerThan.ofAxm! fun {σ} h => (arithmetic_proofs σ).mpr
    (WeakerThan.pbl (𝓢 := 𝗣𝗔) (by_axm h))

theorem consistency_unprovable (consistent : Entailment.Consistent I0Theory.zfcI0) :
    I0Theory.zfcI0 ⊬ arithmeticTranslation.translate arithmeticTheory.standardProvability.con := by
  let : 𝗜𝚺₁ ⪯ arithmeticTheory := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) inferInstance
  let : 𝗣𝗔⁻ ⪯ arithmeticTheory := WeakerThan.trans (inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁) inferInstance
  let : Entailment.Consistent arithmeticTheory := consistent_iff_unprovable_bot.mpr fun proof =>
    consistent_iff_unprovable_bot.mp (arithmeticConsequences_consistent.mpr consistent)
      ((arithmetic_proofs _).mp proof)
  intro proof
  exact ProvabilityAbstraction.con_unprovable (𝔅 := arithmeticTheory.standardProvability)
    ((arithmetic_proofs _).mpr ((arithmeticConsequences_exact _).mpr proof))

end PalomarI0469.ExplicitTarget
