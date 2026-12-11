module
public import Turing.Logic.Membership.Soundness
@[expose] public section

namespace Turing.Logic.Membership

variable {V : Type u} (mem : V → V → Prop)

/-- Satisfaction by an unbundled membership structure, including an empty carrier. -/
def Theory.Models (T : Theory) (E : V → V → Prop) : Prop :=
  ∀ p, T p → ∀ s : Nat → V, eval E p s

/-- A membership structure with a nonempty carrier that satisfies the theory. -/
structure Theory.Model (T : Theory) where
  Carrier : Type u
  mem : Carrier → Carrier → Prop
  nonempty : Nonempty Carrier
  satisfies : T.Models mem

/-- Every deduction from a theory is valid in each structure satisfying its axioms. -/
theorem Theory.provable_valid {T : Theory} (model : T.Models mem) {p : Formula}
    (proved : T.Derives p) (env : Nat → V) : eval mem p env := by
  obtain ⟨context, axioms, deduction⟩ := proved
  exact sound mem deduction env (fun q hq => model q (axioms q hq) env)

/-- Soundness gives consistency for any axiom predicate with an inhabited model. -/
theorem Theory.consistent_of_model (T : Theory) (inhabited : Nonempty V)
    (model : T.Models mem) : T.Consistent := by
  rintro ⟨Γ, axioms, proof⟩
  obtain ⟨point⟩ := inhabited
  exact (sound mem proof) (fun _ => point) (fun p hp => model p (axioms p hp) _)

theorem Theory.Model.consistent {T : Theory} (M : T.Model) : T.Consistent :=
  T.consistent_of_model M.mem M.nonempty M.satisfies

end Turing.Logic.Membership
