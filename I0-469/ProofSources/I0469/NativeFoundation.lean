module
public import I0469.NativeModelSoundness
public import I0469.NativeSetSyntax
public import I0469.WFRank
public import I0469.RankChoiceTheory
public import I0469.NativeSearchAxioms

@[expose] public section
namespace PalomarI0469.NativeFoundation
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open NativeTheory AXSemantics SourceBase
open NativeModelSoundness (emittedTheory)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* theory]

local notation "E" => (fun (x y : V) => x ∈ y)

private theorem native_bundle {c : Nat} (first : 1 ≠ c) (second : 2 ≠ c) :
    Valid E (AXOutput.encoding.bundle 1 2 c) :=
  (models_closedFormula _).mp (Theory.models V theory (Or.inr (.bundle _ _ _ first.symm second.symm)))

/-- The exact native AX instances supply the raw source model, including
collection for every definable relation with parameters. -/
theorem native_bare : BareModel V := by
  have irrefl := models_irreflexive (V := V)
  have fixedBundle := native_bundle (V := V) (c := 3) (by decide) (by decide)
  refine ⟨irrefl, bundle_extensionality irrefl fixedBundle, bundle_container irrefl fixedBundle, ?_⟩
  intro R defR A
  obtain ⟨c, s, domain, high, correct⟩ := NativeSetSyntax.definable_operand irrefl R defR A
  have first : 1 ≠ c := by omega
  have second : 2 ≠ c := by omega
  have holds := @bundle_collection V (fun x y => x ∈ y) irrefl c first second (native_bundle first second) s
  simpa only [Reads, domain, correct] using holds

theorem native_choice : V↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence := by
  let env : Nat → V := fun _ => Classical.arbitrary V
  have actual := (models_closedFormula _).mp (Theory.models V theory (Or.inr SourceAxiom.choice)) env
  exact (AxiomBridge.emitted_choice (models_irreflexive (V := V)) env).mp actual

theorem native_rank : V↓[ℒₛₑₜ] ⊧ RankStatement.sentence := by
  let env : Nat → V := fun _ => Classical.arbitrary V
  have actual := (models_closedFormula _).mp (Theory.models V theory (Or.inr SourceAxiom.rank)) env
  exact (AxiomBridge.emitted_rank (models_irreflexive (V := V)) env).mp actual

theorem wellFounded_models_emitted [Nonempty (WellFoundedPart V)] : (WellFoundedPart V)↓[ℒₛₑₜ] ⊧* emittedTheory := by
  let base := native_bare (V := V)
  letI := base.wf_zf
  constructor
  rintro σ (zf | axioms)
  · exact Theory.models (WellFoundedPart V) 𝗭𝗙 zf
  · rcases axioms with choice | rank
    · change σ = ClosedChoice.sentence at choice
      subst σ
      exact ClosedChoice.models_iff_closed_choice.mpr
        (base.wf_closedChoice (ClosedChoice.models_iff_closed_choice.mp (native_choice (V := V))))
    · change σ = RankStatement.sentence at rank
      subst σ
      exact base.wf_rank (native_rank (V := V))

/-- External consistency transfer between the exact native set theory and
ZF with the two emitted assertions. -/
theorem native_consistent_iff_emitted : Consistent theory ↔ Consistent emittedTheory := by
  rw [consistent_iff_unprovable_bot, consistent_iff_unprovable_bot]
  constructor
  · intro native contradiction
    apply native
    apply SetTheory.complete.{0}
    intro M _ _ _
    letI : Nonempty (WellFoundedPart M) := (native_bare (V := M)).wf_nonempty
    letI := wellFounded_models_emitted (V := M)
    have impossible := models_of_provable (M := WellFoundedPart M) inferInstance contradiction
    exact False.elim (by simpa [models_iff] using impossible)
  · intro emitted contradiction
    exact emitted (WeakerThan.pbl contradiction)

theorem native_consistent_iff_rank_choice : Consistent theory ↔ Consistent RankChoiceTheory.theory :=
  native_consistent_iff_emitted.trans RankChoiceTheory.consistency_iff

theorem searched_consistent_iff_rank_choice :
    Consistent NativeInternalLogic.searchedTheory ↔ Consistent RankChoiceTheory.theory :=
  NativeInternalLogic.searched_consistency_iff_native.trans native_consistent_iff_rank_choice

end PalomarI0469.NativeFoundation
