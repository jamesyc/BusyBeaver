module
public import I0469.RankLevels
public import I0451.Logic.TruthRepresentation
public import I0451.Logic.TruthDefinability

@[expose] public section
namespace PalomarI0469.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode I0451.Logic.SetAssignments
open I0451.Logic.ZFModel (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "diagonal" => I0451.Logic.SetAssignments.identity

/-- On a transitive rank containing ω, the archive's identity comparison
preserves the satisfaction of internally finite formulas. -/
theorem coded_of_truth_family {D j U C : V} (transitive : IsTransitive D) (naturals : (ω : V) ⊆ D)
    (graphs : TruthSets E D U C) (member : j ∈ U) (compare : IdentityTransfer D j C) :
    CodedElementary D j := by
  apply generatedComparison_codedElementary transitive naturals
  apply (generatedComparison_iff D j).mpr
  have idMember : diagonal D ∈ U := by
    rw [truthSets_same_universe graphs]
    exact identity_mem_universe D
  have identityAt (x : V) (hx : x ∈ D) : At E (diagonal D) x x :=
    (diagonal_at D x x).mpr ⟨hx, rfl⟩
  exact ⟨U, C, member, graphs, diagonal D, idMember, identityAt,
    fun R hR hId => compare R hR ⟨diagonal D, hId, identityAt⟩⟩

theorem Witness.elementary {D j U C : V} (w : Witness D j U C)
    (transitive : IsTransitive D) (naturals : (ω : V) ⊆ D) : CodedElementary D j :=
  coded_of_truth_family transitive naturals w.truth w.moved.2 w.identity

/-- The canonical relative truth family satisfies the archive's comparison
clause for any internally elementary self-embedding. -/
theorem truth_family_of_coded {D j : V} (elementary : CodedElementary D j) :
    ∃ U C : V, j ∈ U ∧ TruthSets E D U C ∧ IdentityTransfer D j C := by
  let U := assignments D
  let C := generated D U
  have compare := ((generatedComparison_iff_identity D j).mp elementary.generatedComparison).2
  refine ⟨U, C, elementary.1, generated_truthSets D, ?_⟩
  intro R hR witnessed
  obtain ⟨e, hE, fixed⟩ := witnessed
  have eU : e ∈ U := ((mem_generated R D U).mp hR).1 _ hE
  have values (x : V) (hx : x ∈ D) (y : V) : At E e x y ↔ At E (diagonal D) x y := by
    obtain ⟨image, actual, unique⟩ := ((mem_universe D e).mp eU).2 ⟨x, hx⟩
    rw [diagonal_at]
    constructor
    · intro edge
      exact ⟨hx, (unique y edge).trans (unique x (fixed x hx)).symm⟩
    · rintro ⟨_, same⟩
      rw [same]
      exact fixed x hx
  exact compare R hR ((generated_respects_values hR eU (identity_mem_universe D) values).mp hE)

/-- Once the represented level contains the model's naturals, the rank
clause supplies a cumulative level and its internally elementary map. -/
theorem Witness.ranked_embedding {D j U C : V} (w : Witness D j U C) (naturals : (ω : V) ⊆ D) :
    ∃ α : Ordinal V, D = cumulativeLevel (α : V) ∧ CodedElementary D j ∧
      ∃ p ∈ D, ¬ At E j p p := by
  obtain ⟨L, stages, belongs⟩ := w.rank
  obtain ⟨α, ordinal, shape⟩ := RankStage.stages_are_levels stages D belongs
  have transitive : IsTransitive D := shape.symm ▸ RankStage.level_transitive ordinal.toOrdinal
  obtain ⟨p, inD, moved, _⟩ := w.moved.1
  exact ⟨ordinal.toOrdinal, shape, w.elementary transitive naturals, p, inD,
    fun same => moved ((edge_iff_at j p p).mpr same)⟩

end PalomarI0469.RankStatement
