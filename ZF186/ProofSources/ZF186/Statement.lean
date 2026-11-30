module
public import ZF186.Machine.Literal
public import ZF192Support.Palomar.Definitions.Statement
@[expose] public section

namespace PalomarZF186
open PalomarZF192Theory

/-- The sentence means blank-tape halting of the exact table in every ZF model. -/
def Represents186 (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
  ∀ s : Nat → V, eval E H s ↔ PalomarZF186History.InternalLinkedHalts E

/-- Conditional independence of the exact machine's blank-tape halting. -/
def Exact186Claim : Prop := ∃ H : Formula, Represents186 H ∧
  (Consistent → ¬ Provable (Neg H)) ∧
  (ArithmeticSigma1Sound → (¬ Provable H) ∧ (¬ Provable (Neg H)))

end PalomarZF186
