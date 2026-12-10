module
public import I0_387.Compatibility.Arithmetic
public import I0_387.Compatibility.Axiom

/-! The published independence claim with its two concrete sentence definitions. -/
@[expose] public section
namespace I0_387.Standalone
open I0451.Logic (NamedFormula)
open I0451.Standalone

abbrev Models {V : Type} (E : V → V → Prop) : Prop :=
  Model E ∧ Choice E ∧ ∀ env, eval E env i0Axiom

/-- Provability in ZFC + I₀, expressed by validity in its membership
models via ordinary first-order completeness. -/
abbrev Provable (sentence : NamedFormula) : Prop :=
  ∀ (V : Type) (E : V → V → Prop), Nonempty V → Models E → ∀ env, eval E env sentence

def RepresentsArithmetic (p : SigmaFormula) (φ : NamedFormula) : Prop :=
  p.bound 0 ∧ φ.freeLabels = [] ∧
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ env values : Nat → V, (∀ i, NatObject E (values i)) →
        (eval E env φ ↔ p.internalEval E values)

abbrev SigmaOneSound : Prop :=
  ∀ (p : SigmaFormula) (φ : NamedFormula), RepresentsArithmetic p φ →
    Provable φ → ∀ env : Nat → Nat, p.natEval env

/-- Consistency gives actual nonhalting and the unprovability of
nonhalting. Arithmetic Σ₁ soundness gives independence. -/
abbrev ExactClaim : Prop :=
  (∀ env : Nat → Nat, haltingArithmetic.natEval env ↔ blankHalts) ∧
    ∃ h : NamedFormula, RepresentsArithmetic haltingArithmetic h ∧
      ((¬Provable .falsity) → (¬blankHalts) ∧ (¬Provable (.imp h .falsity))) ∧
      (SigmaOneSound → (¬Provable h) ∧ (¬Provable (.imp h .falsity)))

end I0_387.Standalone
