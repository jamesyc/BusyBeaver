module
public import I0469.ClosedChoice

@[expose] public section
namespace PalomarI0469.RankStage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The shared quantifier in the fused rank-stage clause from the archive. -/
def stageFormula : SetTheorySemisentence 2 :=
  “L D. (∀ a ∈ L, ∀ x ∈ a, ∃ b ∈ L, ∀ y,
    (y ∈ x → y ∈ b) ∧ ((∀ z ∈ y, z ∈ b) → y ∈ a)) ∧ D ∈ L”

/-- The moved-parent clause with the same inclusion bound used by the archive. -/
def movedFormula : SetTheorySemisentence 3 :=
  “D j U. (∃ p, (p ∈ D ∧ ¬!ClosedChoice.edgeFormula j p p) ∧
    (∀ a ∈ D, ∀ b ∈ a, ∀ z ∈ b, z ∈ p)) ∧ j ∈ U”

variable {V : Type*} [SetStructure V]

def Fused (L a : V) : Prop := ∀ x ∈ a, ∃ b ∈ L, x ⊆ b ∧ ∀ y, y ⊆ b → y ∈ a

/-- An explicit membership equation for the union of the power sets of
the earlier stages belonging to `a`. -/
def Equation (L a : V) : Prop := ∀ x, x ∈ a ↔ ∃ b ∈ L, b ∈ a ∧ x ⊆ b

theorem fused_iff_equation (L a : V) : Fused L a ↔ Equation L a := by
  constructor
  · intro fused x
    constructor
    · intro hx
      obtain ⟨b, inL, bound, covered⟩ := fused x hx
      exact ⟨b, inL, covered b (fun _ h => h), bound⟩
    · rintro ⟨b, _, inside, bound⟩
      obtain ⟨c, _, large, covered⟩ := fused b inside
      exact covered x fun z hz => large z (bound z hz)
  · intro equation x inside
    obtain ⟨b, inL, inA, bound⟩ := (equation x).mp inside
    exact ⟨b, inL, bound, fun y sub => (equation y).mpr ⟨b, inL, inA, sub⟩⟩

theorem eval_stage (L D : V) : stageFormula.Evalb ![L, D] ↔ (∀ a ∈ L, Equation L a) ∧ D ∈ L := by
  have reading : stageFormula.Evalb ![L, D] ↔
      (∀ a ∈ L, ∀ x ∈ a, ∃ b ∈ L, ∀ y, (y ∈ x → y ∈ b) ∧ (y ⊆ b → y ∈ a)) ∧ D ∈ L := by
    simp [stageFormula, subset_def]
  rw [reading]
  constructor
  · rintro ⟨stages, anchor⟩
    refine ⟨fun a ha => (fused_iff_equation L a).mp ?_, anchor⟩
    intro x hx
    obtain ⟨b, hb, h⟩ := stages a ha x hx
    exact ⟨b, hb, fun y => (h y).1, fun y => (h y).2⟩
  · rintro ⟨stages, anchor⟩
    refine ⟨fun a ha x hx => ?_, anchor⟩
    obtain ⟨b, hb, lower, upper⟩ := (fused_iff_equation L a).mpr (stages a ha) x hx
    exact ⟨b, hb, fun y => ⟨lower y, upper y⟩⟩

def Filled (D j U : V) : Prop :=
  (∃ p ∈ D, ¬ClosedChoice.Edge j p p ∧ ∀ a ∈ D, ∀ b ∈ a, b ⊆ p) ∧ j ∈ U

theorem eval_moved (D j U : V) : movedFormula.Evalb ![D, j, U] ↔ Filled D j U := by
  simp [movedFormula, Filled, subset_def, and_assoc]

theorem filled_moves {D j U : V} (filled : Filled D j U)
    (total : ∀ p ∈ D, ∃ y, ClosedChoice.Edge j p y) :
    ∃ p ∈ D, ∃ y, ClosedChoice.Edge j p y ∧ y ≠ p ∧ (∀ a ∈ D, ∀ b ∈ a, b ⊆ p) := by
  obtain ⟨⟨p, inside, fixed, large⟩, _⟩ := filled
  obtain ⟨y, graph⟩ := total p inside
  refine ⟨p, inside, y, graph, ?_, large⟩
  intro eq
  exact fixed (by simpa only [eq] using graph)

end PalomarI0469.RankStage
