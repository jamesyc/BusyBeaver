module
public import I0469.ArithmeticHalting
public import I0469.I0Theory
public import I0451.Standalone.ModelBridge
public import I0451.Standalone.SigmaBridge

@[expose] public section
namespace PalomarI0469.Standalone
open I0451.Logic (NamedFormula)
open I0451.Standalone

/-- The proper ultrapower formulation of I₀. Its elementary map acts
on L(V_{λ+1}), moves an ordinal below λ, and has its V_λ restriction
in L(V_{λ+1}). -/
def i0Axiom : NamedFormula := ofFoundationSentence I0Theory.i0SetAxiom

/-- The Σ₁ sentence asserting a finite halting run of the literal machine. -/
def haltingArithmetic : SigmaFormula := SigmaBridge.formula PalomarI0469.arithmeticHalting.val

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
  (∀ env : Nat → Nat, haltingArithmetic.natEval env ↔ BinaryTape.Halts machine blank) ∧
    ∃ h : NamedFormula, RepresentsArithmetic haltingArithmetic h ∧
      ((¬Provable .falsity) → (¬BinaryTape.Halts machine blank) ∧ (¬Provable (.imp h .falsity))) ∧
      (SigmaOneSound → (¬Provable h) ∧ (¬Provable (.imp h .falsity)))

end PalomarI0469.Standalone
