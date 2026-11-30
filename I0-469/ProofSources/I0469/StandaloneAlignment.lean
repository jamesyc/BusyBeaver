module
public import I0469.StandaloneStatement
public import I0469.ArithmeticEffectiveBridge
public import I0469.EffectiveTarget
public import I0469.NativeFoundation

@[expose] public section
namespace PalomarI0469.Standalone
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Standalone
open I0451.Logic (NamedFormula)
open I0Theory (zfcI0 i0SetAxiom)
open I0451.Omega (arithmeticConsequences)
open NativeInternalLogic (searchedTheory literal_nonhalting_iff_searched_consistent)
open ZF207.OmegaInterpretation

instance : 𝗘𝗤 ℒₛₑₜ ⪯ zfcI0 := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

attribute [local irreducible] i0SetAxiom

theorem models_iff {V : Type} [SetStructure V] [Nonempty V] :
    Models (fun (x y : V) => x ∈ y) ↔ V↓[ℒₛₑₜ] ⊧* zfcI0 := by
  constructor
  · rintro ⟨zf, ac, i0⟩
    constructor
    rintro σ ((base | choice) | rank)
    · exact (zf_of_model zf).models_set base
    · change σ = Axiom.choice at choice
      subst σ
      exact choice_iff.mp ac
    · change σ = i0SetAxiom at rank
      subst σ
      let env : Nat → V := fun _ => Classical.arbitrary V
      exact (ofFoundationSentence_eval _ env).mp (i0 env)
  · intro h
    letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := zfcI0) h
    exact ⟨model_of_zf, choice_iff.mpr (h.models_set (.inl (.inr rfl))),
      fun env => (ofFoundationSentence_eval _ env).mpr (h.models_set (.inr rfl))⟩

private theorem provable_of_interpretation {f : NamedFormula} {φ : SetTheorySentence}
    (interpret : ∀ (V : Type) [SetStructure V] [Nonempty V] (s : Nat → V),
      eval (fun x y : V => x ∈ y) s f ↔ V↓[ℒₛₑₜ] ⊧ φ) : Provable f ↔ zfcI0 ⊢ φ := by
  constructor
  · intro valid
    apply SetTheory.complete.{0}
    intro V _ _ h
    let s : Nat → V := fun _ => Classical.arbitrary V
    exact (interpret V s).mp (valid V _ inferInstance (models_iff.mpr h) s)
  · intro proof V E nonempty model s
    letI : Nonempty V := nonempty
    letI : SetStructure V := ⟨fun a b => E b a⟩
    exact (interpret V s).mpr (models_of_provable (models_iff.mp model) proof)

theorem provable_iff (φ : SetTheorySentence) : Provable (ofFoundationSentence φ) ↔ zfcI0 ⊢ φ :=
  provable_of_interpretation fun _ _ _ s => ofFoundationSentence_eval _ s

theorem provable_negation_iff (φ : SetTheorySentence) :
    Provable (.imp (ofFoundationSentence φ) .falsity) ↔ zfcI0 ⊢ ∼φ :=
  provable_of_interpretation fun V _ _ s => by
    simp only [eval, FFL.FirstOrder.models_iff, Semiformula.Realize,
      LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq]
    exact not_congr (ofFoundationSentence_eval _ _)

theorem consistent_iff : (¬Provable .falsity) ↔ Consistent zfcI0 :=
  (not_congr (provable_of_interpretation (φ := ⊥) (fun _ _ _ _ => Iff.rfl))).trans
    consistent_iff_unprovable_bot.symm

private theorem represents {p : ArithmeticSentence} (shaped : SigmaBridge.Good p) :
    RepresentsArithmetic (SigmaBridge.formula p) (ofFoundationSentence (arithmeticTranslation.translate p)) := by
  refine ⟨SigmaBridge.formula_bound p shaped, ofFoundationSentence_closed _, ?_⟩
  intro V E ne model s env _
  letI : Nonempty V := ne
  letI : SetStructure V := ⟨fun a b => E b a⟩
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_model model
  have read := DirectTranslation.Model.translate_iff (π := arithmeticTranslation) (M := V) (σ := p)
  rw [interpreted_structure_eq_standard (V := V)] at read
  have arithmetic := SigmaBridge.formula_zf (V := V) p shaped ![] env (fun i => i.elim0)
  change (SigmaBridge.formula p).internalEval E env ↔ _ at arithmetic
  exact (ofFoundationSentence_eval _ s).trans (read.trans (by
    simpa only [FFL.FirstOrder.models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1] using arithmetic.symm))

theorem arithmetic_sound (sound : SigmaOneSound) : I0451.ArithmeticSigmaOneSound zfcI0 := by
  intro σ proof
  have good : SigmaBridge.Good σ.val := SigmaBridge.good_of_hierarchy σ.sigma_prop (.inl ⟨rfl, le_rfl⟩)
  have truth := sound _ _ (represents good) ((provable_iff _).mpr proof) (fun _ => 0)
  have standard := (SigmaBridge.formula_nat _ good ![] (fun _ => 0) (fun i => i.elim0)).mp truth
  simpa only [FFL.FirstOrder.models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1] using standard

private theorem sound_consistency (sound : I0451.ArithmeticSigmaOneSound zfcI0) : Consistent zfcI0 := by
  apply consistent_iff_unprovable_bot.mpr
  intro refutation
  let falseSentence : 𝚺ᴬ₁.Sentence := .mkSigma “⊥”
  have impossible := sound falseSentence (Entailment.efq ⨀ refutation)
  simp [falseSentence] at impossible

theorem assemble_of_no_nonhalting_proof
    (relative : Consistent zfcI0 → Consistent RankChoiceTheory.theory)
    (noNonhalt : Consistent zfcI0 → zfcI0 ⊬ ∼setHalting) :
    ExactClaim := by
  have never (consistent : Consistent zfcI0) : ¬ BinaryTape.Halts machine blank :=
    literal_nonhalting_iff_searched_consistent.mpr
      (NativeFoundation.searched_consistent_iff_rank_choice.mpr (relative consistent))
  have good : SigmaBridge.Good arithmeticHalting.val :=
    SigmaBridge.good_of_hierarchy arithmeticHalting.sigma_prop (.inl ⟨rfl, le_rfl⟩)
  refine ⟨?_, ofFoundationSentence setHalting, represents good, ?_, ?_⟩
  · intro s
    exact (SigmaBridge.formula_nat _ good ![] s (fun i => i.elim0)).trans
      (by simpa only [FFL.FirstOrder.models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1] using arithmetic_halts_exact)
  · intro consistent
    have con := consistent_iff.mp consistent
    exact ⟨never con, fun proof => noNonhalt con ((provable_negation_iff _).mp proof)⟩
  · intro sound
    have arithmetic := arithmetic_sound sound
    have con := sound_consistency arithmetic
    exact ⟨fun proof => halting_unprovable arithmetic (never con) ((provable_iff _).mp proof),
      fun proof => noNonhalt con ((provable_negation_iff _).mp proof)⟩

theorem assemble_claim
    (relative : Consistent zfcI0 → Consistent RankChoiceTheory.theory)
    (transport : arithmeticConsequences zfcI0 ⊢ searchedTheory.consistent.val 🡒 EffectiveTarget.consistencySentence) :
    ExactClaim :=
  assemble_of_no_nonhalting_proof relative fun consistent =>
    EffectiveTarget.no_nonhalting_proof consistent
      (C_trans (WeakerThan.pbl ArithmeticMachine.pa_nonhalting_implies_searched_consistency) transport)

end PalomarI0469.Standalone
