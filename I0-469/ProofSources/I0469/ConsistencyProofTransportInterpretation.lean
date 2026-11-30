module
public import I0469.ConsistencyProofTransportTarget
public import I0469.StandaloneAlignment

@[expose] public section
namespace PalomarI0469.ExplicitTarget
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic I0451.Omega ZF207.Internal.Arith ZF207.OmegaInterpretation
open NativeInternalLogic (searchedTheory)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Translate internal set proofs of closed omega statements. The source
checker has exactly the finite axioms and the two uniform schema graphs in
`setEnumeration_eval`. -/
def TranslatesOmegaProofs (ι : Interp) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∀ p : V, IsFormula ℒₒᵣ p → shift ℒₒᵣ p = p →
    Bootstrapping.Provable setTheory (kax omegaReader p) → Bootstrapping.Provable searchedTheory (kax ι p)

private theorem derivable_padding {U : SetTheory} [U.Δ₁] {s : V} (hs : IsFormulaSet ℒₛₑₜ s) (n : V) :
    Derivable U (insert (qqVerums n) s) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  · simpa using Derivable.verum (T := U) (show IsFormulaSet ℒₛₑₜ (insert (^⊤ : V) s) by simp [hs]) (by simp)
  · rename_i n ih
    rw [qqVerums_succ]
    exact Derivable.and (Derivable.verum (by simp [hs]) (by simp)) ih

theorem uniform_axiom_translation {U : SetTheory} [U.Δ₁] (ι : Interp) (enum : 𝚺ᴬ₁.Semisentence 1)
    (translate : ∀ p : V, IsFormula ℒₒᵣ p → shift ℒₒᵣ p = p →
      enum.val.Evalb ![p] → Bootstrapping.Provable U (kax ι p)) :
    AxStep ι (UniformCraig.theory ℒₒᵣ enum) U V := by
  intro p member marker mark
  obtain ⟨s, _, n, _, rfl, form, closed, _, cert⟩ := (UniformCraig.mem_iff ℒₒᵣ enum p).mp member
  have translated := translate s form closed ((UniformCraig.witness_spec enum s).mpr ⟨n, cert⟩)
  let m := Bootstrapping.neg ℒₛₑₜ (markAt ι marker)
  let j := J ι marker 0 s
  have hm : IsFormula ℒₛₑₜ m := IsSemiformula.neg_iff.mpr (markAt_semiformula ι mark)
  have hj : IsFormula ℒₛₑₜ j := J_semiformula ι 0 s form marker mark
  have d : Derivable U (insert m (insert j (0 : V))) := by
    apply derivable_of_kax' ι form mark
    have ctx : IsFormulaSet ℒₛₑₜ (insert (kax ι s) (insert m (insert j (0 : V)))) := by
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · exact kax_formula ι form
      · exact pair_formulaSet hm hj y hy
    apply Derivable.wk ctx _ (internal_provable_iff_internal_derivable.mp translated)
    intro a ha
    have same : a = kax ι s := by simpa using ha
    simp [same]
  rw [J_and form.isUFormula (IsSemiformula.qqVerums (n := (0 : V)) n).isUFormula, J_verums]
  change Derivable U (insert m (insert (j ^⋏ qqVerums n) (0 : V)))
  have swap (a b : V) : insert a (insert b (0 : V)) = insert b (insert a (0 : V)) :=
    mem_ext fun y => by simp [or_comm]
  rw [swap]
  exact Derivable.and ((swap m j) ▸ d) (derivable_padding (singleton_formulaSet hm) n)

theorem axiom_translation {U : SetTheory} [U.Δ₁] (ι : Interp)
    (translate : ∀ p : V, IsFormula ℒₒᵣ p → shift ℒₒᵣ p = p →
      Bootstrapping.Provable setTheory (kax omegaReader p) → Bootstrapping.Provable U (kax ι p)) :
    AxStep ι arithmeticTheory U V :=
  uniform_axiom_translation ι arithmeticEnumeration fun p form closed h =>
    translate p form closed ((arithmeticEnumeration_eval p).mp h)

theorem no_nonhalting_of_transfer
    (transfer : 𝗣𝗔 ⊢ searchedTheory.consistent.val 🡒 arithmeticTheory.consistent.val)
    (hcon : Entailment.Consistent I0Theory.zfcI0) : I0Theory.zfcI0 ⊬ ∼setHalting := by
  intro proof
  apply consistency_unprovable hcon
  apply (arithmeticConsequences_exact _).mp
  have negated : arithmeticTranslation.translate (∼arithmeticHalting.val) = ∼setHalting :=
    (arithmeticTranslation.translate : ArithmeticSentence →ˡᶜ SetTheorySentence).map_neg' _
  exact (WeakerThan.pbl (𝓢 := 𝗣𝗔)
    (C_trans ArithmeticMachine.pa_nonhalting_implies_searched_consistency transfer)) ⨀
    ((arithmeticConsequences_exact _).mpr (negated.symm ▸ proof))

/-- The set-proof translation suffices for the nonhalting independence
direction for the literal machine. -/
theorem no_nonhalting_proof (ι : Interp) (facts : InterpFacts ι searchedTheory)
    (inhabited : searchedTheory ⊢ ∃¹ ι.mark)
    (translate : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], TranslatesOmegaProofs ι V)
    (hcon : Entailment.Consistent I0Theory.zfcI0) : I0Theory.zfcI0 ⊬ ∼setHalting :=
  no_nonhalting_of_transfer
    (ConsistencyProofTransport.pa_transfer ι facts inhabited (fun V _ _ => axiom_translation ι (translate V))) hcon

theorem assemble_claim
    (relative : Entailment.Consistent I0Theory.zfcI0 → Entailment.Consistent RankChoiceTheory.theory)
    (ι : Interp) (facts : InterpFacts ι searchedTheory) (inhabited : searchedTheory ⊢ ∃¹ ι.mark)
    (translate : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], TranslatesOmegaProofs ι V) :
    Standalone.ExactClaim :=
  Standalone.assemble_of_no_nonhalting_proof relative (no_nonhalting_proof ι facts inhabited translate)

end PalomarI0469.ExplicitTarget
