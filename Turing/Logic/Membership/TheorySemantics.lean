module
public import Turing.Logic.Membership.Soundness
@[expose] public section

namespace Turing.Logic.Membership

variable {V : Type u} (mem : V → V → Prop)

def Theory.Models (T : Theory) (E : V → V → Prop) : Prop :=
  ∀ p, T p → ∀ s : Nat → V, eval E p s

/-- An unbundled satisfaction predicate, including for empty carriers. -/
abbrev Theory.SatisfiesTheory (T : Theory) (E : V → V → Prop) : Prop := T.Models E

/-- A membership structure with a nonempty carrier that satisfies the theory. -/
structure Theory.Model (T : Theory) where
  Carrier : Type u
  mem : Carrier → Carrier → Prop
  nonempty : Nonempty Carrier
  satisfies : T.SatisfiesTheory mem

/-- Soundness gives consistency for any axiom predicate with an inhabited model. -/
theorem Theory.consistent_of_model (T : Theory) (inhabited : Nonempty V)
    (model : T.Models mem) : T.Consistent := by
  rintro ⟨Γ, axioms, proof⟩
  obtain ⟨point⟩ := inhabited
  exact (sound mem proof) (fun _ => point) (fun p hp => model p (axioms p hp) _)

theorem Theory.Model.consistent {T : Theory} (M : T.Model) : T.Consistent :=
  T.consistent_of_model M.mem M.nonempty M.satisfies

end Turing.Logic.Membership
