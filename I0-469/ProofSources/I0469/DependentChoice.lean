module
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace PalomarI0469

/-! The pointed relation principle used in the ZIP's DC-SHORT argument.
The predicates here are ordinary Lean relations on a type. -/

def Serial {α : Type} (R : α → α → Prop) : Prop := ∀ x, ∃ y, R x y

def PointedDC (α : Type) : Prop :=
  ∀ R : α → α → Prop, Serial R → ∀ x, ∃ f : Nat → α, f 0 = x ∧ ∀ n, R (f n) (f (n + 1))

def PointedSubrelation (α : Type) : Prop :=
  ∀ (R : α → α → Prop) (x y : α), R x y →
    ∃ g : α → α → Prop,
      (∀ u v, g u v → R u v) ∧ g x y ∧
      ∀ u v, g u v → (∃ w, R v w) →
        ∃ w, g v w ∧ ∀ z, g v z → z = w

private theorem subrelation_of_dc {α : Type} (dc : PointedDC α) : PointedSubrelation α := by
  classical
  intro R x y first
  let totalized u v := R u v ∨ u = v ∧ ¬ ∃ w, R u w
  have serial : Serial totalized := by
    intro u
    by_cases outgoing : ∃ w, R u w
    · obtain ⟨v, edge⟩ := outgoing
      exact ⟨v, Or.inl edge⟩
    · exact ⟨u, Or.inr ⟨rfl, outgoing⟩⟩
  obtain ⟨tail, starts, walkTail⟩ := dc totalized serial y
  let f : Nat → α
    | 0 => x
    | i + 1 => tail i
  have walk (n : Nat) : totalized (f n) (f (n + 1)) := by
    cases n with
    | zero => exact Or.inl (by change R x (tail 0); rw [starts]; exact first)
    | succ n => exact walkTail n
  let g u v := R u v ∧ ∃ i, f i = u ∧ f (i + 1) = v ∧ ∀ j, j < i → f j ≠ u
  refine ⟨g, fun _ _ h => h.1, ⟨first, 0, rfl, starts, fun j hj => by omega⟩, ?_⟩
  rintro u v ⟨_, i, _, ends, _⟩ outgoing
  have hit : ∃ n, f n = v := ⟨i + 1, ends⟩
  let k := Nat.find hit
  have atK : f k = v := Nat.find_spec hit
  have least (j : Nat) (lt : j < k) : f j ≠ v := Nat.find_min hit lt
  have actual : R v (f (k + 1)) := by
    have edge := walk k
    change R (f k) (f (k + 1)) ∨ f k = f (k + 1) ∧ ¬ ∃ w, R (f k) w at edge
    rw [atK] at edge
    exact edge.resolve_right (fun h => h.2 outgoing)
  refine ⟨f (k + 1), ⟨actual, k, atK, rfl, least⟩, ?_⟩
  rintro z ⟨_, m, atM, result, leastM⟩
  have eq : m = k := Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => leastM k lt atK))
    (Nat.le_of_not_gt (fun lt => least m lt atM))
  exact (eq ▸ result).symm

private theorem dc_of_subrelation {α : Type} (select : PointedSubrelation α) : PointedDC α := by
  classical
  intro R serial x
  obtain ⟨y, edge⟩ := serial x
  obtain ⟨g, sub, first, next⟩ := select R x y edge
  let Reached := { v : α // ∃ u, g u v }
  have successor (v : Reached) : ∃ w, g v.val w := by
    obtain ⟨u, prev⟩ := v.property
    obtain ⟨w, edge, _⟩ := next u v.val prev (serial v.val)
    exact ⟨w, edge⟩
  let advance (v : Reached) : Reached :=
    ⟨Classical.choose (successor v), v.val, Classical.choose_spec (successor v)⟩
  let tail : Nat → Reached := Nat.rec ⟨y, x, first⟩ (fun _ v => advance v)
  let f : Nat → α
    | 0 => x
    | n + 1 => (tail n).val
  refine ⟨f, rfl, ?_⟩
  intro n
  cases n with
  | zero => exact edge
  | succ n => exact sub _ _ (Classical.choose_spec (successor (tail n)))

/-- Allowing terminal vertices in the compact axiom gives exactly pointed DC. -/
theorem pointed_subrelation_iff_dc (α : Type) :
    PointedSubrelation α ↔ PointedDC α :=
  ⟨dc_of_subrelation, subrelation_of_dc⟩

/-- The 469-state variant starts from a point and asks for a domain
closed under the chosen successors of nonterminal points. -/
def ClosedSubrelation (α : Type) : Prop :=
  ∀ (R : α → α → Prop) (a : α), ∃ (D : α → Prop) (g : α → α → Prop),
    D a ∧ (∀ u v, g u v → R u v) ∧
    ∀ x, D x → (∃ z, R x z) → ∃ y, D y ∧ g x y ∧ ∀ z, g x z → z = y

private theorem closed_of_dc {α : Type} (dc : PointedDC α) : ClosedSubrelation α := by
  classical
  intro R a
  by_cases start : ∃ b, R a b
  · obtain ⟨b, first⟩ := start
    obtain ⟨g, sub, edge, follows⟩ := subrelation_of_dc dc R a b first
    let G u v := g u v ∧ (u = a → v = b)
    let D x := x = a ∨ ∃ u, G u x
    refine ⟨D, G, Or.inl rfl, fun _ _ h => sub _ _ h.1, ?_⟩
    intro x belongs outgoing
    by_cases initial : x = a
    · subst x
      have chosen : G a b := ⟨edge, fun _ => rfl⟩
      exact ⟨b, Or.inr ⟨a, chosen⟩, chosen, fun _ h => h.2 rfl⟩
    · obtain ⟨pred, previous⟩ := belongs.resolve_left initial
      obtain ⟨y, next, unique⟩ := follows pred x previous.1 outgoing
      have chosen : G x y := ⟨next, fun eq => (initial eq).elim⟩
      exact ⟨y, Or.inr ⟨x, chosen⟩, chosen, fun z h => unique z h.1⟩
  · refine ⟨(· = a), fun _ _ => False, rfl, fun _ _ h => h.elim, ?_⟩
    intro x eq outgoing
    exact (start (eq ▸ outgoing)).elim

private theorem dc_of_closed {α : Type} (closed : ClosedSubrelation α) : PointedDC α := by
  classical
  intro R serial a
  obtain ⟨D, g, first, sub, follows⟩ := closed R a
  have step (x : {x // D x}) : ∃ y : {y // D y}, g x.val y.val := by
    obtain ⟨y, hy, edge, _⟩ := follows x.val x.property (serial x.val)
    exact ⟨⟨y, hy⟩, edge⟩
  let f : Nat → {x // D x} := Nat.rec ⟨a, first⟩ (fun _ x => Classical.choose (step x))
  exact ⟨fun n => (f n).val, rfl, fun n => sub _ _ (Classical.choose_spec (step (f n)))⟩

theorem closed_subrelation_iff_dc (α : Type) : ClosedSubrelation α ↔ PointedDC α :=
  ⟨dc_of_closed, closed_of_dc⟩

end PalomarI0469
