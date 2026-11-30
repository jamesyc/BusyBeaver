module
public import I0469.AXSemantics
public import I0469.AxiomBridge
public import I0469.ProofWords
public import I0469.NativeTheory
public import I0451.Logic.RankCollection

@[expose] public section
namespace PalomarI0469.NativeModelSoundness
open AXSemantics NativeFormula ProofWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic (BundleModel assign)

theorem derives_valid {V : Type} {E : V → V → Prop} (model : BundleModel E)
    (choice : Valid E ExtraOutput.choiceCode) (rank : Valid E ExtraOutput.rankCode)
    {f : Nat} (proof : Derives f) : Valid E f := by
  induction proof with
  | truth => exact eval_zero E
  | choice => exact choice
  | rank => exact rank
  | head a b c x f member => exact heads_valid model.irrefl a b c x f member
  | bundle _ _ _ left right => exact bundle_valid model left.symm right.symm
  | gen label f _ ih =>
    intro s
    rw [eval_all]
    exact fun value => ih (assign s label value)
  | @mp a b _ _ ihA ihB => exact fun s => (eval_imp E s a b).mp (ihB s) (ihA s)

/-- A membership model of the two emitted axioms and the CXVG principles
rules out blank-tape halting. -/
theorem nonhalting_of_model {V : Type} [SetStructure V] [Nonempty V]
    (model : BundleModel (fun (x y : V) => x ∈ y))
    (choice : V↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence) (rank : V↓[ℒₛₑₜ] ⊧ RankStatement.sentence) :
    ¬ BinaryTape.Halts machine blank := by
  intro halt
  let E := fun (x y : V) => x ∈ y
  have c : Valid E ExtraOutput.choiceCode := fun s => (AxiomBridge.emitted_choice model.irrefl s).mpr choice
  have j : Valid E ExtraOutput.rankCode := fun s => (AxiomBridge.emitted_rank model.irrefl s).mpr rank
  let env : Nat → V := fun _ => Classical.arbitrary V
  have unsound := derives_valid model c j (literal_halts_iff_refutation.mp halt) env
  exact refutation_false (E := E) model.irrefl env unsound

theorem nonhalting_of_zf_model {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (choice : V↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence) (rank : V↓[ℒₛₑₜ] ⊧ RankStatement.sentence) :
    ¬ BinaryTape.Halts machine blank :=
  nonhalting_of_model (I0451.Logic.ZFModel.bundleModel I0451.Logic.ZFModel.boundedCollection_of_zf) choice rank

def emittedTheory : SetTheory := (𝗭𝗙 : SetTheory) ∪ ({ClosedChoice.sentence} ∪ {RankStatement.sentence})

instance : (𝗭𝗙 : SetTheory) ⪯ emittedTheory :=
  FFL.Entailment.WeakerThan.ofSubset fun _ h => Or.inl h

instance : 𝗘𝗤 ℒₛₑₜ ⪯ emittedTheory :=
  FFL.Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

theorem models_native {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* emittedTheory] :
    M↓[ℒₛₑₜ] ⊧* NativeTheory.theory := by
  let : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := emittedTheory) inferInstance
  let E := fun (x y : M) => x ∈ y
  have bundle : BundleModel E :=
    I0451.Logic.ZFModel.bundleModel I0451.Logic.ZFModel.boundedCollection_of_zf
  have choice : M↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence := Theory.models M emittedTheory (Or.inr (.inl rfl))
  have rank : M↓[ℒₛₑₜ] ⊧ RankStatement.sentence := Theory.models M emittedTheory (Or.inr (.inr rfl))
  constructor
  rintro σ (logical | source)
  · exact Theory.models M (𝗘𝗤 ℒₛₑₜ) logical
  · cases source with
    | irrefl => simpa [NativeTheory.irreflexivity, models_iff] using (mem_irrefl (V := M))
    | choice => exact (NativeTheory.models_closedFormula _).mpr fun s =>
        (AxiomBridge.emitted_choice bundle.irrefl s).mpr choice
    | rank => exact (NativeTheory.models_closedFormula _).mpr fun s =>
        (AxiomBridge.emitted_rank bundle.irrefl s).mpr rank
    | head a b c x f member =>
      exact (NativeTheory.models_closedFormula (V := M) _).mpr (heads_valid bundle.irrefl a b c x f member)
    | bundle a b c left right =>
      exact (NativeTheory.models_closedFormula (V := M) _).mpr (bundle_valid bundle left.symm right.symm)

instance : NativeTheory.theory ⪯ emittedTheory :=
  FFL.Entailment.WeakerThan.ofAxm! fun h => SetTheory.complete.{0} emittedTheory _ fun M _ _ _ =>
    letI : M↓[ℒₛₑₜ] ⊧* NativeTheory.theory := models_native
    Theory.models M NativeTheory.theory h

/-- The exact emitted theory's first-order consistency suffices for
literal nonhalting. -/
theorem nonhalting_of_emitted_consistency (consistent : FFL.Entailment.Consistent emittedTheory) :
    ¬ BinaryTape.Halts machine blank := by
  apply NativeTheory.nonhalting_of_consistent
  apply FFL.Entailment.consistent_iff_unprovable_bot.mpr
  intro refuted
  exact FFL.Entailment.consistent_iff_unprovable_bot.mp consistent (FFL.Entailment.WeakerThan.pbl refuted)

end PalomarI0469.NativeModelSoundness
