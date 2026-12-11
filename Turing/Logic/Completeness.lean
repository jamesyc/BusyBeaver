module
public import Turing.Logic.HenkinModel

open Turing.Logic.Membership

@[expose] public section

namespace Turing.Logic.Membership.Theory

/-- A closed sentence valid in every relation model of a theory is derivable
from its axioms when they are closed and include the equality axioms. -/
theorem complete (T : Theory) (closedAxioms : ∀ q, T q → Closed q)
    (equality : EqualityAxioms T) {p : Formula} (closed : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), Nonempty V → (∀ q, T q → ∀ env, eval E q env) →
      ∀ env : Nat → V, eval E p env) : T.Derives p := by
  classical
  by_cases consistent : T.Consistent
  · apply Classical.byContradiction
    intro missing
    let extension := Theory.add T (Neg p)
    have consistentExt : extension.Consistent :=
      Theory.consistent_add_iff_not_derives_neg.mpr (fun hn => missing hn.neg_elim)
    have closedExt : ∀ p, extension p → Closed p := fun q h =>
      h.elim (fun eq => eq.symm ▸ And.intro closed trivial) (closedAxioms q)
    have eqExt : Theory.EqualityAxioms extension :=
      ⟨Or.inr equality.refl,Or.inr equality.symm,Or.inr equality.trans,Or.inr equality.membership⟩
    obtain ⟨V,E,⟨listing⟩,model⟩ := countable_model_of_consistency extension consistentExt closedExt eqExt
    let env : Nat → V := fun _ => listing.get 0
    exact model (Neg p) (Or.inl rfl) env
      (valid V E ⟨env 0⟩ (fun q ax => model q (Or.inr ax)) env)
  · exact (Classical.byContradiction (fun hn => consistent hn) : Theory.Derives T .bot).explode

end Turing.Logic.Membership.Theory
