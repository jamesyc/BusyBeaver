module
public import Turing.SetTheory.Classes.Coded.Hierarchy

@[expose] public section

open Turing.SetTheory
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.ZFModel
open Turing.FirstOrder.MembershipFragment (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

def ordinalFormula : Formula 1 :=
  let transitive : Formula 3 := .imp ((.mem 0 1 : Formula 3).conjunction (.mem 1 2)) (.mem 0 2)
  let order : Formula 3 := .imp ((.mem 1 0 : Formula 3).negation)
    (.imp ((.eq 1 0 : Formula 3).negation) (.mem 0 1))
  let trichotomy : Formula 3 := .imp ((.mem 1 2 : Formula 3).conjunction (.mem 0 2)) order
  transitive.universal.universal.conjunction trichotomy.universal.universal

theorem ordinal_formula_eval {P : V → Prop} (transitive : ∀ a, P a → ∀ b ∈ a, P b) (x : Subtype P) :
    ordinalFormula.eval (fun a b : Subtype P => a.val ∈ b.val) ![x] ↔ IsOrdinal x.val := by
  classical
  simp only [ordinalFormula, Formula.eval_conjunction, Formula.eval_universal, Formula.eval, Formula.eval_negation]
  change ((∀ y z : Subtype P, z.val ∈ y.val ∧ y.val ∈ x.val → z.val ∈ x.val) ∧
    (∀ y z : Subtype P, y.val ∈ x.val ∧ z.val ∈ x.val →
      (y.val ∈ z.val → False) → ((y = z → False) → z.val ∈ y.val))) ↔ IsOrdinal x.val
  rw [isOrdinal_iff]
  constructor
  · rintro ⟨trans, tri⟩
    let point (a : V) (inside : a ∈ x.val) : Subtype P := ⟨a, transitive _ x.property _ inside⟩
    refine ⟨⟨?_⟩, ?_⟩
    · intro y hy z hz
      let y' := point y hy
      let z' : Subtype P := ⟨z, transitive _ y'.property _ hz⟩
      exact trans y' z' ⟨hz, hy⟩
    · intro y hy z hz
      let y' := point y hy
      let z' := point z hz
      by_cases left : y ∈ z
      · exact Or.inl left
      by_cases same : y = z
      · exact Or.inr (Or.inl same)
      exact Or.inr (Or.inr (tri y' z' ⟨hy, hz⟩ left (fun eq => same (congrArg Subtype.val eq))))
  · rintro ⟨trans, tri⟩
    refine ⟨fun y z h => trans.transitive _ h.2 _ h.1, fun y z h left middle => ?_⟩
    rcases tri _ h.1 _ h.2 with hy | eq | hz
    · exact (left hy).elim
    · exact (middle (Subtype.ext eq)).elim
    · exact hz

private noncomputable def ordinalSlice (S : V) : V := sep S IsOrdinal inferInstance

private theorem slice_ordinal {S : V} (transitive : IsTransitive S) : IsOrdinal (ordinalSlice S) := by
  rw [isOrdinal_iff]
  refine ⟨⟨?_⟩, ?_⟩
  · intro y inside z below
    obtain ⟨yS, yOrd⟩ := (mem_sep_iff.mp inside : y ∈ S ∧ IsOrdinal y)
    exact mem_sep_iff.mpr ⟨transitive.transitive _ yS _ below, yOrd.of_mem below⟩
  · intro y inside z also
    have yOrd : IsOrdinal y := (mem_sep_iff.mp inside : y ∈ S ∧ IsOrdinal y).2
    have zOrd : IsOrdinal z := (mem_sep_iff.mp also : z ∈ S ∧ IsOrdinal z).2
    rcases lt_trichotomy yOrd.toOrdinal zOrd.toOrdinal with earlier | equal | later
    · exact Or.inl earlier
    · exact Or.inr (Or.inl (congrArg Ordinal.val equal))
    · exact Or.inr (Or.inr later)

private theorem slice_definable {S : V} (transitive : IsTransitive S) : ordinalSlice S ∈ definableSubsets S := by
  apply subset_defined_in_stage ordinalFormula (![] : Fin 0 → Domain E S)
  · intro x hx
    exact (mem_sep_iff.mp hx : x ∈ S ∧ IsOrdinal x).1
  · intro x
    have membership : x.val ∈ ordinalSlice S ↔ IsOrdinal x.val := by
      simp [ordinalSlice, x.property]
    have env : Fin.cases x (![] : Fin 0 → Domain E S) = ![x] := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [env]
    exact membership.trans (ordinal_formula_eval transitive.transitive x).symm

private theorem ordinal_next_stage (X : V) (α : Ordinal V)
    (included : (α : V) ⊆ relativeConstructibleStage X (α : V)) :
    (α : V) ∈ relativeConstructibleStage X (α.succ : V) := by
  let S := relativeConstructibleStage X (α : V)
  have transitive : IsTransitive S := stages_transitive X α
  let slice : Ordinal V := ⟨ordinalSlice S, slice_ordinal transitive⟩
  have bounded : α ≤ slice := by
    intro a member
    change a ∈ ordinalSlice S
    rw [ordinalSlice, mem_sep_iff]
    exact ⟨included _ member, α.ordinal.of_mem member⟩
  have inNext : slice.val ∈ relativeConstructibleStage X (α.succ : V) :=
    (stage_successor X α).symm ▸ slice_definable transitive
  rcases lt_or_eq_of_le bounded with earlier | equal
  · exact (stages_transitive X α.succ).transitive _ inNext _ earlier
  · exact (congrArg Ordinal.val equal).symm ▸ inNext

/-- Each constructible stage contains every ordinal below its stage
index, for any set parameter. -/
theorem ordinals_in_stage (X : V) (α : Ordinal V) : (α : V) ⊆ relativeConstructibleStage X (α : V) := by
  let P (a : V) := a ⊆ relativeConstructibleStage X a
  have defined : ℒₛₑₜ-predicate[V] P := by
    have stages := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous b inside
  let β : Ordinal V := (IsOrdinal.of_mem inside).toOrdinal
  have here := ordinal_next_stage X β (previous β inside)
  have width : β.succ ≤ a := fun y member =>
    (mem_succ_iff.mp member).elim (fun eq => eq.symm ▸ inside) (fun earlier => a.ordinal.transitive _ inside _ earlier)
  rcases lt_or_eq_of_le width with earlier | equal
  · exact stages_monotone X a _ earlier _ here
  · have val : β.val = b := rfl
    simpa only [equal, val] using here

theorem class_ordinal (X : V) (α : Ordinal V) : RelativeConstructible X (α : V) :=
  ⟨α.succ, α.succ.ordinal, ordinal_next_stage X α (ordinals_in_stage X α)⟩

end Turing.SetTheory.RelativeHierarchy
