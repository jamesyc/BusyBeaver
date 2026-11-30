module
public import I0469.I0InverseReflectionSentence

public section
namespace PalomarI0469.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (Domain)
open I0451.Logic.ZFModel (cumulativeLevel relativeConstructibleStage domainMem)
open MembershipFormula RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The three names in the fixed sentence are the lower rank, its
power-set carrier, and the unchanged length γ. No bad tree is named. -/
@[expose] def StageHasBadRule (W C γ S : V) : Prop :=
  ∃ w c i : Domain (fun x y : V => x ∈ y) S, w.val = W ∧ c.val = C ∧ i.val = γ ∧
    (lower badRuleDef id Empty.elim).eval (domainMem S) ![w,c,i]

theorem stageHasBadRule_iff {W C γ S : V} (tr : IsTransitive S) (hw : W ∈ S) (hc : C ∈ S) (hi : γ ∈ S) :
    StageHasBadRule W C γ S ↔ ∃ r ∈ S, ¬SolvesTable W C γ r := by
  constructor
  · rintro ⟨w,c,i,rfl,rfl,rfl,bad⟩
    exact (bad_rule_in_stage tr w c i).mp bad
  · intro bad
    exact ⟨⟨W,hw⟩,⟨C,hc⟩,⟨γ,hi⟩,rfl,rfl,rfl,(bad_rule_in_stage tr _ _ _).mpr bad⟩

/-- Goldberg 6.21 needs only downward transfer of one fixed sentence.
Its bad rule can change when passing to the smaller stage. The length
parameter must be the same ordinal on both sides. -/
theorem history_choice_of_fixed_sentence (height γ Θ : Ordinal V) (closed : RankStatement.SuccClosed height)
    (fits : γ.val ⊆ cumulativeLevel height.val)
    (locate : let W := cumulativeLevel height.val; let C := ℘ W
      ∀ r ⊆ (γ.val ×ˢ C) ×ˢ C, ¬SolvesTable W C γ.val r →
        ∃ α : Ordinal V, α < Θ ∧ StageHasBadRule W C γ.val (relativeConstructibleStage C α.val))
    (reflect : let W := cumulativeLevel height.val; let C := ℘ W
      ∀ α : Ordinal V, α < Θ → StageHasBadRule W C γ.val (relativeConstructibleStage C α.val) →
        ∃ δ : Ordinal V, γ < δ ∧ δ < height ∧ RankStatement.SuccClosed δ ∧
          let W' := cumulativeLevel δ.val; let C' := ℘ W'
          ∃ ξ : Ordinal V, StageHasBadRule W' C' γ.val (relativeConstructibleStage C' ξ.val))
    (shortChoice : ∀ δ : Ordinal V, γ < δ → δ < height → RankStatement.SuccClosed δ →
      OrdinalChoice.HistoryChoiceOn γ.val (℘ (cumulativeLevel δ.val))) :
    OrdinalChoice.HistoryChoiceOn γ.val (℘ (cumulativeLevel height.val)) := by
  apply (history_choice_iff_bounded_tables height γ closed fits).mpr
  intro r bound
  by_contra failure
  let W := cumulativeLevel height.val
  let C := ℘ W
  obtain ⟨α,small,upper⟩ := locate r bound failure
  obtain ⟨δ,above,below,limit,ξ,w,c,i,wEq,cEq,iEq,lowerBad⟩ := reflect α small upper
  obtain ⟨t,_,bad⟩ := (bad_rule_in_stage (stages_transitive (℘ (cumulativeLevel δ.val)) ξ) w c i).mp lowerBad
  rw [wEq,cEq,iEq] at bad
  have indices : γ.val ⊆ cumulativeLevel δ.val :=
    subset_trans (le_of_lt above : γ ≤ δ) (RankStage.ordinal_subset_level δ)
  exact bad (solves_table_of_history_choice δ γ limit indices (shortChoice δ above below limit) t)

end PalomarI0469.InverseReflection
