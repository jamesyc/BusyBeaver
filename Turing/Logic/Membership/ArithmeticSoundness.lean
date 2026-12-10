module
public import Turing.Logic.Membership.TheorySemantics
public import Turing.SetTheory.Arithmetic.Internal
@[expose] public section

namespace Turing.Logic.Membership

/-- Semantics for an arithmetic syntax in standard naturals and in the
natural numbers of a membership model. Each syntax supplies its own scope check. -/
structure ArithmeticReading (S : Type) where
  closed : S → Prop
  standard : S → (Nat → Nat) → Prop
  internal : S → {V : Type} → (V → V → Prop) → (Nat → V) → Prop

namespace ArithmeticReading

variable {S : Type} (R : ArithmeticReading S) (T : Theory)

def Represents (φ : S) (ψ : Formula) : Prop :=
  Closed ψ ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → T.Models E →
    ∀ s env, (∀ i, Turing.SetTheory.Arithmetic.NatObject E (env i)) →
      (eval E ψ s ↔ R.internal φ E env)

def Sound : Prop := ∀ φ, R.closed φ → ∀ ψ, R.Represents T φ ψ →
  T.Derives ψ → ∀ s, R.standard φ s

/-- A representation valid in every model of the base is valid in every extension. -/
theorem Represents.extension {U : Theory} {φ : S} {ψ : Formula} (h : R.Represents T φ ψ)
    (included : ∀ p, T p → U p) : R.Represents U φ ψ :=
  ⟨h.1, fun V E inh model => h.2 V E inh (fun p hp => model p (included p hp))⟩

end ArithmeticReading
end Turing.Logic.Membership
