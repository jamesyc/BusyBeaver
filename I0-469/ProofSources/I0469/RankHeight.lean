module
public import I0469.RankElementarity
public import I0469.RankNaturals
public import I0451.Logic.FiniteFormulaEncoding

@[expose] public section
namespace PalomarI0469.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode I0451.Logic.SetAssignments
open I0451.Logic.ZFModel (cumulativeLevel mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)

def SuccClosed (α : Ordinal V) : Prop := ∀ β < α, β.succ < α

theorem succ_or_closed (α : Ordinal V) : (∃ β : Ordinal V, α = β.succ) ∨ SuccClosed α := by
  classical
  by_cases closed : SuccClosed α
  · exact .inr closed
  · obtain ⟨β, failed⟩ := Classical.not_forall.mp closed
    have below : β < α := by
      by_contra no
      exact failed (fun yes => (no yes).elim)
    have stays : ¬β.succ < α := fun h => failed (fun _ => h)
    have le : β.succ ≤ α := Ordinal.subset_succ_iff.mpr below
    exact .inl ⟨β, le_antisymm (le_of_not_gt stays) le⟩

private theorem singleton_level {x : V} {α : Ordinal V} (inLevel : x ∈ cumulativeLevel (α : V)) :
    ({x} : V) ∈ cumulativeLevel (α.succ : V) := by
  rw [RankStage.level_succ, mem_power_iff]
  intro y member
  simpa using (mem_singleton_iff.mp member).symm ▸ inLevel

private theorem double_singleton_at_limit {α : Ordinal V} (closed : SuccClosed α)
    {x : V} (inLevel : x ∈ cumulativeLevel (α : V)) : ({{x}} : V) ∈ cumulativeLevel (α : V) := by
  obtain ⟨β, lt, sub⟩ := (mem_cumulativeLevel α).mp inLevel
  let b : Ordinal V := (IsOrdinal.of_mem lt).toOrdinal
  have atB : x ∈ cumulativeLevel (b.succ : V) := by
    rw [RankStage.level_succ, mem_power_iff]
    exact sub
  have below : b.succ.succ.succ < α := closed _ (closed _ (closed _ lt))
  exact cumulativeLevel_mono (le_of_lt below) _ (singleton_level (singleton_level atB))

private def largestFormula : I0451.Identity.Formula 1 :=
  .universal (.universal (.imp (.mem 0 1) (.mem 0 2)))

private theorem eval_largest {D : V} (trans : IsTransitive D) (p : Domain E D) :
    largestFormula.eval (fun (x y : Domain E D) => E x.val y.val) ![p] ↔
      ∀ x ∈ D, x ⊆ p.val := by
  simp only [largestFormula, I0451.Identity.Formula.eval_universal, I0451.Identity.Formula.eval]
  change (∀ x y : Domain E D, y.val ∈ x.val → y.val ∈ p.val) ↔ _
  constructor
  · intro h x hx y hy
    exact h ⟨x, hx⟩ ⟨y, trans.transitive x hx y hy⟩ hy
  · intro h x y hy
    exact h x.val x.property y.val hy

theorem largest_fixed {D : V} (trans : IsTransitive D) {f : Domain E D → Domain E D}
    (elementary : I0451.Identity.Elementary (fun x y => E x.val y.val) f) (p : Domain E D)
    (largest : ∀ x ∈ D, x ⊆ p.val) : f p = p := by
  have old := (eval_largest trans p).mpr largest
  have vals : f ∘ (![p] : Fin 1 → Domain E D) = ![f p] := by
    funext i
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have preserved := (elementary largestFormula ![p]).mp old
  rw [vals] at preserved
  have new := (eval_largest trans (f p)).mp preserved
  exact Subtype.ext (subset_antisymm (largest _ (f p).property) (new _ p.property))

/-- In a ZF model, once the represented domain contains ω, the filled
parent forces a level of double-successor height. -/
theorem Witness.double_successor {D j U C : V} (w : Witness D j U C) (naturals : (ω : V) ⊆ D) :
    ∃ γ : Ordinal V, D = cumulativeLevel (γ.succ.succ : V) ∧ CodedElementary D j ∧
      ∃ p ∈ D, ¬At E j p p := by
  obtain ⟨α, level, coded, moves⟩ := w.ranked_embedding naturals
  obtain ⟨p, inD, moved, covers⟩ := w.moved.1
  have notClosed : ¬SuccClosed α := by
    intro closed
    have double : ({{p}} : V) ∈ D := level.symm ▸ double_singleton_at_limit closed (level ▸ inD)
    exact mem_irrefl p (covers {{p}} double {p} (by simp) p (by simp))
  obtain ⟨β, successor⟩ := (succ_or_closed α).resolve_right notClosed
  have level' : D = cumulativeLevel (β.succ : V) := by simpa only [successor] using level
  have powers : D = ℘ (cumulativeLevel (β : V)) := level'.trans (RankStage.level_succ β)
  have βNotClosed : ¬SuccClosed β := by
    intro closed
    have subset : p ⊆ cumulativeLevel (β : V) := mem_power_iff.mp (powers ▸ inD)
    have contains : cumulativeLevel (β : V) ⊆ p := by
      intro x member
      have double := double_singleton_at_limit closed member
      have inDomain : ({{x}} : V) ∈ D := level'.symm ▸ cumulativeLevel_mono (le_of_lt β.lt_succ) _ double
      exact covers {{x}} inDomain {x} (by simp) x (by simp)
    have shape : p = cumulativeLevel (β : V) := subset_antisymm subset contains
    have maximal : ∀ x ∈ D, x ⊆ p := by
      intro x hx
      rw [shape]
      exact mem_power_iff.mp (powers ▸ hx)
    obtain ⟨f, code, elementary⟩ := coded.decoded_elementary
    have trans : IsTransitive D := level'.symm ▸ RankStage.level_transitive β.succ
    let pt : Domain E D := ⟨p, inD⟩
    have fixed := largest_fixed trans elementary pt maximal
    exact moved ((edge_iff_at j p p).mpr ((code.at_iff pt p).mpr (congrArg Subtype.val fixed)))
  obtain ⟨γ, successor'⟩ := (succ_or_closed β).resolve_right βNotClosed
  exact ⟨γ, by simpa only [successor'] using level', coded, moves⟩

/-- The emitted rank axiom supplies a nontrivial internally elementary
self-embedding at a double-successor level. -/
theorem Witness.double_successor_of_witness {D j U C : V} (w : Witness D j U C) :
    ∃ γ : Ordinal V, D = cumulativeLevel (γ.succ.succ : V) ∧ CodedElementary D j ∧
      ∃ p ∈ D, ¬At E j p p :=
  w.double_successor w.rank_has_naturals

end PalomarI0469.RankStatement
