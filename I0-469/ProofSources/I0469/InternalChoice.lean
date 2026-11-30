module
public import I0469.ClosedChoice
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

@[expose] public section
namespace PalomarI0469.InternalChoice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Pointed dependent choice over the model's own sets and natural numbers. -/
def PointedDC (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : Prop :=
  ∀ r X a : V, r ⊆ X ×ˢ X → a ∈ X →
    (∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ r) →
    ∃ c ∈ X ^ (ω : V), ⟨0, a⟩ₖ ∈ c ∧
      ∀ n ∈ (ω : V), ∀ x y, ⟨n, x⟩ₖ ∈ c → ⟨SetTheory.succ n, y⟩ₖ ∈ c → ⟨x, y⟩ₖ ∈ r

private def UniqueNext (g x : V) : Prop := ∃! y, ⟨x, y⟩ₖ ∈ g

private def Step (g a x y : V) : Prop :=
  (UniqueNext g x ∧ ⟨x, y⟩ₖ ∈ g) ∨ (¬UniqueNext g x ∧ y = a)

private theorem step_unique (g a x : V) : ∃! y, Step g a x y := by
  classical
  by_cases step : UniqueNext g x
  · obtain ⟨y, edge, unique⟩ := step
    have witness : UniqueNext g x := ⟨y, edge, unique⟩
    exact ⟨y, .inl ⟨witness, edge⟩, fun z h => unique z (h.resolve_right (fun bad => bad.1 witness)).2⟩
  · simp [Step, step]

private noncomputable def next (g a x : V) : V := Classical.choose! (step_unique g a x)

private theorem next_iff (g a x y : V) : y = next g a x ↔ Step g a x y :=
  Classical.choose!_eq_iff_right (step_unique g a x)

/-- The selected graph supplies the recursive step on its domain. A default
value makes the graph total when it is used elsewhere. -/
private def blueprint : NaturalNumberRec.Blueprint 2 where
  zero := “y g a. y = a”
  succ := “y x n g a.
    ((∃! z, !ClosedChoice.edgeFormula g x z) ∧ !ClosedChoice.edgeFormula g x y) ∨
    (¬(∃! z, !ClosedChoice.edgeFormula g x z) ∧ y = a)”

private noncomputable def iterate : NaturalNumberRec.Construction V blueprint where
  zero := fun v => v 1
  succ := fun v _ x => next (v 0) (v 1) x
  zero_defined := ⟨fun v => by simp [blueprint]⟩
  succ_defined := ⟨fun v => by simp [blueprint, next_iff, Step, UniqueNext]⟩

private theorem value_definable (g a : V) : ℒₛₑₜ-function₁[V] (iterate.result ![g, a]) := by
  refine ⟨Rew.embSubsts (![#0, #1, &g, &a] : Fin 4 → Semiterm ℒₛₑₜ V 2) ▹ blueprint.resultDef,
    fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have arguments : (Semiterm.val (L := ℒₛₑₜ) v id ∘
      (![#0, #1, &g, &a] : Fin 4 → Semiterm ℒₛₑₜ V 2)) = ![v 0, v 1, g, a] := by
    funext i
    have cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl <;> rfl
  rw [arguments]
  let args : Fin 4 → V := ![v 0, v 1, g, a]
  have params : (fun i : Fin 2 => args i.succ.succ) = ![g, a] := by
    funext i
    have small : i = 0 ∨ i = 1 := by omega
    rcases small with rfl | rfl <;> rfl
  have spec := iterate.result_defined.iff args
  change blueprint.resultDef.Evalb args ↔ args 0 = iterate.result (fun i => args i.succ.succ) (args 1) at spec
  rw [params] at spec
  exact spec

/-- Iterate the unique selected successor on the internal natural numbers.
The resulting sequence is a set in the model, even for nonstandard ω. -/
theorem pointed_of_closed (closed : ClosedChoice.ClosedChoiceOn (fun (r x y : V) => ⟨x, y⟩ₖ ∈ r)) :
    PointedDC V := by
  intro r X a confined starts serial
  obtain ⟨g, D, ⟨first, sub⟩, follows⟩ := closed r a
  have step (x : V) (inD : x ∈ D) (inX : x ∈ X) :
      next g a x ∈ D ∧ next g a x ∈ X ∧ ⟨x, next g a x⟩ₖ ∈ r := by
    have existsEdge : ∃ y, ⟨x, y⟩ₖ ∈ r := by
      obtain ⟨y, _, edge⟩ := serial x inX
      exact ⟨y, edge⟩
    obtain ⟨y, kept, edge, unique⟩ := follows x inD existsEdge
    have same : y = next g a x := (next_iff g a x y).mpr (.inl ⟨⟨y, edge, unique⟩, edge⟩)
    have inR : ⟨x, y⟩ₖ ∈ r := sub _ edge
    have atX : y ∈ X := (show x ∈ X ∧ y ∈ X by simpa using confined _ inR).2
    simpa only [← same] using (show y ∈ D ∧ y ∈ X ∧ ⟨x, y⟩ₖ ∈ r from ⟨kept, atX, inR⟩)
  let value := iterate.result ![g, a]
  have zero : value 0 = a := iterate.result_zero ![g, a]
  have succ (n : V) (hn : n ∈ (ω : V)) : value (SetTheory.succ n) = next g a (value n) :=
    iterate.result_succ ![g, a] hn
  have valueDef : ℒₛₑₜ-function₁[V] value := value_definable g a
  have inside : ∀ n ∈ (ω : V), value n ∈ D ∧ value n ∈ X := by
    apply naturalNumber_induction
    · definability
    · simpa only [zero] using And.intro first starts
    · intro n hn ih
      rw [succ n hn]
      exact ⟨(step _ ih.1 ih.2).1, (step _ ih.1 ih.2).2.1⟩
  obtain ⟨c, spec⟩ := separation_exists ((ω : V) ×ˢ X)
    (fun p => ∃ n : V, p = ⟨n, value n⟩ₖ) (by definability)
  have graph (n y : V) (hn : n ∈ (ω : V)) : ⟨n, y⟩ₖ ∈ c ↔ y = value n := by
    rw [spec]
    constructor
    · rintro ⟨_, j, eq⟩
      obtain ⟨rfl, result⟩ := kpair_iff.mp eq
      exact result
    · rintro rfl
      exact ⟨by simpa using And.intro hn (inside n hn).2, n, rfl⟩
  refine ⟨c, mem_function.intro (fun p hp => ((spec p).mp hp).1) ?_,
    (graph 0 a zero_mem_ω).mpr zero.symm, ?_⟩
  · intro n hn
    exact ⟨value n, (graph n _ hn).mpr rfl, fun y hy => (graph n y hn).mp hy⟩
  · intro n hn x y hx hy
    rw [(graph n x hn).mp hx, (graph _ y (ω_succ_closed hn)).mp hy, succ n hn]
    exact (step _ (inside n hn).1 (inside n hn).2).2.2

theorem pointed_of_sentence (h : V↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence) : PointedDC V :=
  pointed_of_closed (ClosedChoice.models_iff_kuratowski.mp h)

private def FirstVisit (c x n : V) : Prop :=
  n ∈ (ω : V) ∧ ⟨n, x⟩ₖ ∈ c ∧ ∀ j ∈ n, ⟨j, x⟩ₖ ∉ c

private theorem first_visit {c X x : V} (function : c ∈ X ^ (ω : V)) (visited : x ∈ range c) :
    ∃ n, FirstVisit c x n := by
  obtain ⟨j, hit⟩ := mem_range_iff.mp visited
  obtain ⟨A, spec⟩ := separation_exists (ω : V) (fun n => ⟨n, x⟩ₖ ∈ c) (by definability)
  have : IsNonempty A := ⟨j, (spec j).mpr ⟨(mem_of_mem_functions function hit).1, hit⟩⟩
  obtain ⟨n, hn, least⟩ := foundation A
  have inSet := (spec n).mp hn
  refine ⟨n, inSet.1, inSet.2, fun k hk hit' => ?_⟩
  exact least k ((spec k).mpr ⟨(mem_of_mem_functions function hit').1, hit'⟩) hk

private theorem first_unique {c x n m : V} (first : FirstVisit c x n) (other : FirstVisit c x m) : n = m := by
  rcases IsOrdinal.ω.trichotomy n first.1 m other.1 with lt | eq | gt
  · exact (other.2.2 n lt first.2.1).elim
  · exact eq
  · exact (first.2.2 m gt other.2.1).elim

private def Selected (c p : V) : Prop :=
  ∃ x y n, p = ⟨x, y⟩ₖ ∧ FirstVisit c x n ∧ ⟨SetTheory.succ n, y⟩ₖ ∈ c

set_option maxHeartbeats 600000 in
private theorem selected_definable (c : V) : ℒₛₑₜ-predicate[V] (Selected c) := by
  unfold Selected FirstVisit
  definability

/-- Complete the relation by adding loops only at terminal points. A
pointed chain in it then selects actual edges at the least occurrences. -/
theorem closed_of_pointed (dc : PointedDC V) :
    ClosedChoice.ClosedChoiceOn (fun (r x y : V) => ⟨x, y⟩ₖ ∈ r) := by
  classical
  intro r a
  let X := insert a (domain r ∪ range r)
  have start : a ∈ X := by simp [X]
  have endpoints {x y : V} (e : ⟨x, y⟩ₖ ∈ r) : x ∈ X ∧ y ∈ X := by
    have left := mem_domain_of_kpair_mem e
    have right := mem_range_of_kpair_mem e
    simp [X, mem_union_iff, left, right]
  let totalEdge (x y : V) := ⟨x, y⟩ₖ ∈ r ∨ x = y ∧ ¬ ∃ z, ⟨x, z⟩ₖ ∈ r
  obtain ⟨r', complete⟩ := separation_exists (X ×ˢ X)
    (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧ totalEdge x y) (by dsimp [totalEdge]; definability)
  have serial : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ r' := by
    intro x hx
    by_cases edge : ∃ y, ⟨x, y⟩ₖ ∈ r
    · obtain ⟨y, found⟩ := edge
      have hy := (endpoints found).2
      exact ⟨y, hy, (complete _).mpr ⟨by simpa using And.intro hx hy,
        x, y, rfl, Or.inl found⟩⟩
    · exact ⟨x, hx, (complete _).mpr ⟨by simpa using And.intro hx hx,
        x, x, rfl, Or.inr ⟨rfl, edge⟩⟩⟩
  obtain ⟨c, function, atZero, chain⟩ := dc r' X a (fun _ h => ((complete _).mp h).1) start serial
  obtain ⟨g, spec⟩ := separation_exists r (Selected c) (selected_definable c)
  refine ⟨g, range c, ⟨mem_range_iff.mpr ⟨0, atZero⟩, fun p h => ((spec p).mp h).1⟩, ?_⟩
  intro x visited outgoing
  obtain ⟨n, first⟩ := first_visit function visited
  obtain ⟨y, hy, unique⟩ := exists_unique_of_mem_function function _ (ω_succ_closed first.1)
  obtain ⟨_, u, v, same, good⟩ := (complete _).mp (chain n first.1 x y first.2.1 hy)
  obtain ⟨left, right⟩ := kpair_iff.mp same
  subst u
  subst v
  have original : ⟨x, y⟩ₖ ∈ r := good.resolve_right (fun h => h.2 outgoing)
  refine ⟨y, mem_range_iff.mpr ⟨_, hy⟩, (spec _).mpr ⟨original, x, y, n, rfl, first, hy⟩, ?_⟩
  intro z hz
  obtain ⟨_, u, v, m, same, earlier, edge⟩ := (spec _).mp hz
  obtain ⟨left, right⟩ := kpair_iff.mp same
  subst u
  subst v
  have eq : n = m := first_unique first earlier
  exact unique z (by simpa only [eq] using edge)

theorem sentence_iff_pointed : V↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence ↔ PointedDC V :=
  ⟨pointed_of_sentence, fun dc => ClosedChoice.models_iff_kuratowski.mpr (closed_of_pointed dc)⟩

def pointedSentence : SetTheorySentence :=
  “∀ r X a, (∀ p ∈ r, ∃ x ∈ X, ∃ y ∈ X, !kpair.dfn p x y) → a ∈ X →
    (∀ x ∈ X, ∃ y ∈ X, !ClosedChoice.edgeFormula r x y) →
    ∃ w f c z, !isω w ∧ !function.dfn f X w ∧ c ∈ f ∧ !isEmpty z ∧
      !ClosedChoice.edgeFormula c z a ∧
      (∀ n ∈ w, ∀ s, !succ.dfn s n → ∀ x y,
        !ClosedChoice.edgeFormula c n x → !ClosedChoice.edgeFormula c s y →
        !ClosedChoice.edgeFormula r x y)”

theorem models_iff_pointed : V↓[ℒₛₑₜ] ⊧ pointedSentence ↔ PointedDC V := by
  simp [pointedSentence, models_iff, PointedDC, subset_def, mem_prod_iff, kpair.defined.iff,
    ω.defined.iff, function.defined.iff, IsEmpty.defined.iff, succ.defined.iff, zero_def, function_def]

/-- The choice formula is provably equivalent to pointed dependent choice
over the Foundation library's Zermelo theory. -/
theorem zermelo_proves_equivalence : (𝗭 : SetTheory) ⊢ ClosedChoice.sentence 🡘 pointedSentence := by
  apply SetTheory.complete.{0}
  intro W _ _ _
  simpa [models_iff] using (sentence_iff_pointed (V := W)).trans (models_iff_pointed (V := W)).symm

end PalomarI0469.InternalChoice
