module
public import Turing.SetTheory.Membership.Context
public import Turing.Logic.Membership

open Turing.Logic.Membership
@[expose] public section

namespace Turing.SetTheory.Membership

open Turing.Logic.FirstOrder

variable {V : Type u} {E r : V → V → Prop}

/-- Free slots 0 and 1 are the two arguments. The remaining live slots
name the finitely many parameters of the membership formula. -/
def PureBinary (E r : V → V → Prop) : Prop :=
  ∃ (params : List V) (p : Formula), Bound p (params.length + 2) ∧
    ∀ s : Nat → V, (∀ i (hi : i < params.length), s (2 + i) = params[i]) →
      (eval E p s ↔ r (s 0) (s 1))

theorem PureBinary.of_formula (p : Formula) (bound : Bound p 2)
    (meaning : ∀ s, eval E p s ↔ r (s 0) (s 1)) : PureBinary E r :=
  ⟨[], p, bound, fun s _ => meaning s⟩

end Turing.SetTheory.Membership
