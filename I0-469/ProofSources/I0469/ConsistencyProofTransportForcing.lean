module
public import I0469.ConsistencyProofTransportInterpretation
public import I0451.Omega.ReaderFacts

@[expose] public section
namespace PalomarI0469.ExplicitTarget
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic I0451.Logic.Tait I0451.Omega ZF207.Internal.Arith ZF207.CKernel.Generic
open NativeInternalLogic (searchedTheory)

private instance : (𝗭𝗙 : SetTheory) ⪯ setTheory := WeakerThan.ofAxm! fun {σ} member =>
  (set_proofs σ).mpr (WeakerThan.pbl (𝓢 := (𝗭𝗙 : SetTheory)) (by_axm member))

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Each arithmetic axiom already carries a set proof. The internal
first-order compiler therefore needs no assumption about the forcing
extension's interpretation of arithmetic. -/
theorem set_refutation_of_arithmetic (proof : Bootstrapping.Provable arithmeticTheory (^⊥ : V)) :
    Bootstrapping.Provable setTheory (^⊥ : V) := by
  have inhabited : setTheory ⊢ ∃¹ omegaReader.mark := by
    apply WeakerThan.pbl (𝓢 := (𝗭𝗙 : SetTheory))
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [models_iff, omegaReader, isEmpty]
    exact ⟨∅, by simp⟩
  exact ConsistencyProofTransport.refutation omegaReader (omegaReader_facts setTheory) inhabited
    (axiom_translation omegaReader fun _ _ _ h => h) proof

private theorem forced_and (L : IntLogic V) {a b : V} (ha : L.Pr a) (hb : L.Pr b) :
    L.Pr (cand a b) :=
  (Logic.Ctx.andIntro (S := L.T.toLogic) (Γ := []) (.thm ha) (.thm hb)).empty

private theorem chi_and {p q : V} (hp : IsUFormula ℒₛₑₜ p) (hq : IsUFormula ℒₛₑₜ q) :
    chiS 0 (p ^⋏ q) = cand (chiS 0 p) (chiS 0 q) := by simp [chiS, tr_and hp hq, posPair]

private theorem forced_padding (L : IntLogic V) (n : V) : L.Pr (chiS 0 (qqVerums n)) := by
  have truth : L.Pr (chiS 0 (^⊤ : V)) := by
    have self : L.Pr (I0451.Logic.Tait.imp (1 : V) 1) := L.T.toLogic.identity 1
    simpa [chiS, tr_verum, posPair, cneg] using self
  induction n using ISigma1.sigma1_succ_induction
  · have := L.pr_definable
    definability
  · simpa using truth
  · rename_i n ih
    rw [qqVerums_succ, chi_and (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula]
    exact forced_and L truth ih

/-- The forcing argument supplies a Σ₁-defined calculus with the Tait
compiler's logical rules, its validity for the target axiom families, and
a native contradiction whenever the calculus derives falsity. Schema
instances range over all internal formulas and arities. -/
structure ForcingInterpretation (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  calculus : IntLogic V
  fixed : ∀ σ ∈ fixedAxioms, calculus.Pr (chiS 0 (⌜σ⌝ : V))
  separation : ∀ n p : V, IsSemiformula ℒₛₑₜ (n + 1) p → shift ℒₛₑₜ p = p →
    calculus.Pr (chiS 0 (separationInstanceCode n p))
  replacement : ∀ n p : V, IsSemiformula ℒₛₑₜ (n + 2) p → shift ℒₛₑₜ p = p →
    calculus.Pr (chiS 0 (replacementInstanceCode n p))
  falsity : calculus.Pr 1 → ArithmeticDerivation.Derivable (1 : V)

theorem ForcingInterpretation.compile (forcing : ForcingInterpretation V)
    (h : Bootstrapping.Provable arithmeticTheory (^⊥ : V)) :
    Bootstrapping.Provable searchedTheory (^⊥ : V) := by
  apply NativeInternalLogic.searched_refutation_iff.mpr
  apply forcing.falsity
  apply refutation_tr forcing.calculus setTheory _ (set_refutation_of_arithmetic h)
  intro p member offset
  obtain ⟨body, _, n, _, rfl, form, _, closed, cert⟩ :=
    (UniformCraig.mem_iff ℒₛₑₜ setEnumeration p).mp member
  have pad := (IsSemiformula.qqVerums (L := ℒₛₑₜ) (n := (0 : V)) n).isUFormula
  rw [chiS_closed (by simp [form.isUFormula, pad]) closed offset, chi_and form.isUFormula pad]
  apply forced_and forcing.calculus _ (forced_padding forcing.calculus n)
  rcases (setEnumeration_eval body).mp ((UniformCraig.witness_spec setEnumeration body).mpr ⟨n, cert⟩) with
    ⟨σ, listed, rfl⟩ | ⟨arity, q, shape, fixed, rfl⟩ | ⟨arity, q, shape, fixed, rfl⟩
  · exact forcing.fixed σ listed
  · exact forcing.separation arity q shape fixed.symm
  · exact forcing.replacement arity q shape fixed.symm

theorem assemble_of_forcing
    (relative : Entailment.Consistent I0Theory.zfcI0 → Entailment.Consistent RankChoiceTheory.theory)
    (forcing : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], Nonempty (ForcingInterpretation V)) :
    Standalone.ExactClaim := by
  apply Standalone.assemble_of_no_nonhalting_proof relative
  apply no_nonhalting_of_transfer
  apply ConsistencyProofTransport.pa_transfer_of_refutations
  intro V _ _
  obtain ⟨interpretation⟩ := forcing V
  exact interpretation.compile

end PalomarI0469.ExplicitTarget
