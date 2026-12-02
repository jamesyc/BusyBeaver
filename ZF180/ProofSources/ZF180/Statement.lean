module
public import ZF180.Machine.Literal
public import ZF192Support.Palomar.Definitions.Statement
@[expose] public section

namespace PalomarZF180
open PalomarZF192Theory

/-- The sentence means blank-tape halting of the exact table in every ZF model. -/
def Represents180 (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
  ∀ s : Nat → V, eval E H s ↔ PalomarZF180History.InternalLinkedHalts E

/-- Conditional independence of the exact machine's blank-tape halting. -/
def Exact180Claim : Prop := ∃ H : Formula, Represents180 H ∧
  (Consistent → ¬ Provable (Neg H)) ∧
  (ArithmeticSigma1Sound → (¬ Provable H) ∧ (¬ Provable (Neg H)))

end PalomarZF180
