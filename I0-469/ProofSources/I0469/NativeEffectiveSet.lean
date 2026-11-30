module
public import I0469.NativeInternalLogic
public import I0469.ProofWords
public import I0451.Omega.NativeTheories
public import Internal.Arith.Closing

@[expose] public section
namespace PalomarI0469.NativeInternalLogic

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZF207.CKernel.Generic
open ZF207.Internal.Arith (singleton_formulaSet)
open I0451.Logic
open I0451.Logic.Tait (IntLogic chiS chiSDef chiS_closed cand cneg tr_and tr_verum tr_falsum posPair negPair evalb_definable
  derivation_tr seqC seqC_elim imp)
open ArithmeticDerivation (Derivable derivesDef_eval modelCodes modelRules modelTag)
open ArithmeticRecode (recode)

noncomputable def searchedSetDef : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “sentence. ∃ formula, !chiSDef formula 0 sentence ∧ !provableDef formula”

/-- A decidable presentation whose axioms are obtained from the literal
machine's provable membership sentences by the shared Craig construction. -/
def searchedTheory : SetTheory := UniformCraig.theory ℒₛₑₜ searchedSetDef

noncomputable instance : searchedTheory.Δ₁ := UniformCraig.theory_delta _ _

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem searched_eval (p : V) : searchedSetDef.val.Evalb ![p] ↔ Derivable (recode (chiS 0 p)) := by
  simp [searchedSetDef, I0451.Logic.Tait.Disj.chiS_defined.iff, provable_eval]

private theorem conjunction_code {p q : V} (left : IsUFormula ℒₛₑₜ p) (right : IsUFormula ℒₛₑₜ q) (offset : V) :
    chiS offset (p ^⋏ q) = cand (chiS offset p) (chiS offset q) := by
  simp [chiS, tr_and left right, posPair]

private theorem truth_code (offset : V) : chiS offset (^⊤ : V) = cneg 1 := by
  simp [chiS, tr_verum, posPair]

private theorem conjunction_refutable {p q : V} (left : Derivable (recode p)) (right : Derivable (recode q)) :
    Derivable (recode (cand p q)) := by
  have built : Derivable ((modelCodes (V := V)).and (recode p) (recode q)) :=
    (Logic.Ctx.andIntro (S := (modelRules (V := V)).hilbert) (Γ := []) (.thm left) (.thm right)).empty
  simpa [cand, cneg, modelCodes, Codes.and, Codes.neg] using built

private theorem padding_provable (n : V) : Derivable (recode (chiS 0 (qqVerums n))) := by
  have top : Derivable (recode (cneg (1 : V))) := by
    change Derivable (recode (I0451.Arithmetization.modelImp 1 1))
    simpa [NativeHilbert.Rules.hilbert, modelRules, modelCodes] using ((modelRules (V := V)).hilbert.identity 1)
  induction n using ISigma1.sigma1_succ_induction with
  | zero => rw [qqVerums_zero, truth_code]; exact top
  | succ n ih =>
    rw [qqVerums_succ, conjunction_code (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula, truth_code]
    exact conjunction_refutable top ih
  | hP =>
    have recodeGraph := ArithmeticRecode.recode_definable (V := V)
    have derives : 𝚺ᴬ₁-Predicate[V] (Derivable : V → Prop) :=
      (evalb_definable ArithmeticDerivation.derivesDef).of_iff (fun v => (derivesDef_eval v).symm)
    definability

theorem searched_axiom_compiles {p : V} (member : p ∈ searchedTheory.Δ₁Class) (offset : V) :
    Derivable (recode (chiS offset p)) := by
  obtain ⟨body, _, stamp, _, rfl, wellFormed, _, closed, accepted⟩ :=
    (UniformCraig.mem_iff ℒₛₑₜ searchedSetDef p).mp member
  have padding := (IsSemiformula.qqVerums (n := (0 : V)) stamp).isUFormula (L := ℒₛₑₜ)
  rw [chiS_closed (by simp [wellFormed.isUFormula, padding]) closed offset,
    conjunction_code wellFormed.isUFormula padding]
  exact conjunction_refutable ((searched_eval body).mp
    ((UniformCraig.witness_spec searchedSetDef body).mpr ⟨stamp, accepted⟩)) (padding_provable stamp)

theorem searched_refutation_compiles [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable searchedTheory (^⊥ : V)) : Derivable (1 : V) :=
  recoded_refutation searchedTheory (fun _ member offset => searched_axiom_compiles member offset) proof

private theorem padded_falsum_refutes [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {stamp : V}
    (member : ((^⊥ : V) ^⋏ qqVerums stamp) ∈ searchedTheory.Δ₁Class) :
    Bootstrapping.Provable searchedTheory (^⊥ : V) := by
  let body : V := ^⊥
  let padding := qqVerums stamp
  let axiomCode := body ^⋏ padding
  let target : V := insert body (0 : V)
  change axiomCode ∈ searchedTheory.Δ₁Class at member
  have head : IsFormula ℒₛₑₜ body := by simp [body]
  have tail : IsFormula ℒₛₑₜ padding := IsSemiformula.qqVerums stamp
  have combined : IsFormula ℒₛₑₜ axiomCode := by simp [axiomCode, head, tail]
  have context : IsFormulaSet ℒₛₑₜ target := singleton_formulaSet head
  have take : Bootstrapping.Derivable searchedTheory (insert axiomCode target) :=
    Bootstrapping.Derivable.by_axm (by simp [combined, context]) axiomCode (by simp) member
  have deny : Bootstrapping.Derivable searchedTheory (insert (Bootstrapping.neg ℒₛₑₜ axiomCode) target) := by
    rw [show Bootstrapping.neg ℒₛₑₜ axiomCode = (^⊤ : V) ^⋎ Bootstrapping.neg ℒₛₑₜ padding by
      simp [axiomCode, body, tail.isUFormula]]
    apply Bootstrapping.Derivable.or_m (p := ^⊤) (q := Bootstrapping.neg ℒₛₑₜ padding) (by simp)
    have shape := IsSemiformula.neg_iff.mpr tail
    exact Bootstrapping.Derivable.verum (by simp [shape, context]) (by simp)
  exact (Bootstrapping.Derivable.cut axiomCode take deny).toProvable

/-- Both directions compare the literal refutation code with the same
effective set theory, including in nonstandard models of PA. -/
theorem searched_refutation_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    Bootstrapping.Provable searchedTheory (^⊥ : V) ↔ Derivable (1 : V) := by
  refine ⟨searched_refutation_compiles, fun proof => ?_⟩
  have candidate : Derivable (recode (chiS 0 (^⊥ : V))) := by
    let L := (modelRules (V := V)).hilbert
    have falseCode : L.Prov (L.neg (L.neg 1)) := L.mp proof (L.k 1 (L.neg 1))
    simpa [chiS, tr_falsum, negPair, cneg, L, NativeHilbert.Rules.hilbert, Codes.neg, modelCodes, modelRules] using falseCode
  obtain ⟨_, member⟩ := UniformCraig.padded_axiom ℒₛₑₜ (p := (^⊥ : V))
    (by simp) (by simp) ((searched_eval _).mpr candidate)
  exact padded_falsum_refutes member

private theorem closed_quote (σ : SetTheorySentence) : shift ℒₛₑₜ (⌜σ⌝ : V) = ⌜σ⌝ := by
  rw [Sentence.quote_def, ← Semiformula.quote_shift]
  simp

/-- Join the reused sequent compiler and the literal proof predicate
for any theorem of the search presentation. -/
theorem searched_theorem_compiles [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {σ : SetTheorySentence} (proof : searchedTheory ⊢ σ) :
    Derivable (recode (chiS 0 (⌜σ⌝ : V))) := by
  let L : IntLogic V := nativeLogic
  obtain ⟨d, checked⟩ := internalize_provability (V := V) proof
  have result := derivation_tr L searchedTheory
    (fun p member offset => (nativeLogic_pr _).mpr (searched_axiom_compiles member offset))
    (d + d) checked.2 d (by simp) le_rfl le_rfl
  rw [checked.1] at result
  have singleton : L.Pr (imp (seqC ({(⌜σ⌝ : V)} : V) d) (chiS 0 (⌜σ⌝ : V))) := by
    apply seqC_elim L
    intro p present
    have same : p = (⌜σ⌝ : V) := by simpa using present
    subst p
    rw [chiS_closed (Sentence.quote_isUFormula σ) (closed_quote σ) d]
    exact L.T.toLogic.identity _
  exact (nativeLogic_pr _).mp (L.T.mp result singleton)

theorem searched_theorem_of_compiled {σ : SetTheorySentence}
    (proof : Derivable (recode (chiS 0 (⌜σ⌝ : Nat)))) : searchedTheory ⊢ σ := by
  obtain ⟨stamp, checked⟩ := (UniformCraig.witness_spec searchedSetDef _).mp ((searched_eval _).mpr proof)
  have member : σ.padding stamp ∈ searchedTheory := by
    change UniformCraig.Axiom ℒₛₑₜ searchedSetDef (⌜σ.padding stamp⌝ : Nat)
    rw [Bootstrapping.Sentence.quote_padding]
    exact UniformCraig.padded ℒₛₑₜ (Sentence.quote_isSemiformula₀ σ) (closed_quote σ)
      (by simpa only [natCast_nat] using checked)
  exact Entailment.K_left (Entailment.by_axm member)

/-- The exact blank-tape run and the effective set theory have the same
refutation condition when their codes are interpreted in natural numbers. -/
theorem literal_nonhalting_iff_searched_consistent :
    ¬ BinaryTape.Halts machine blank ↔ Consistent searchedTheory := by
  have external : Bootstrapping.Provable searchedTheory (^⊥ : Nat) ↔ searchedTheory ⊢ (⊥ : SetTheorySentence) := by
    rw [← FirstOrder.Sentence.quote_falsum (L := ℒₛₑₜ)]
    exact ⟨Bootstrapping.Provable.sound, internalize_provability⟩
  rw [consistent_iff_unprovable_bot]
  exact not_congr (ProofWords.literal_halts_iff_refutation.trans
    ((ArithmeticDerivation.derives_nat 1).symm.trans ((searched_refutation_iff (V := Nat)).symm.trans external)))

end PalomarI0469.NativeInternalLogic
