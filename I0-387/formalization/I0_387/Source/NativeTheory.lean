module
public import I0_387.Source.NativeSoundness

/-! The model-theoretic presentation of the emitted native axioms. -/
@[expose] public section

namespace I0_387.Source.NativeTheory

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0_387Native (CalculusConfig)
open AXSemantics (constructors Valid)
open SetSyntax (closedFormula)

def irreflexivity : SetTheorySentence := “∀ x, x ∉ x”

inductive Axiom (C : CalculusConfig) : SetTheorySentence → Prop where
  | irrefl : Axiom C irreflexivity
  | choice : Axiom C (closedFormula C.choiceCode)
  | rank : Axiom C (closedFormula C.rankCode)
  | head (a b c x f : Nat) : f ∈ AX.heads constructors a b c x → Axiom C (closedFormula f)
  | bundle (a b c : Nat) : c ≠ a → c ≠ b →
    Axiom C (closedFormula (AX.oldBundle constructors (AX.factors constructors a b c)))

def theory (C : CalculusConfig) : SetTheory := {σ | σ ∈ 𝗘𝗤 ℒₛₑₜ ∨ Axiom C σ}

instance (C : CalculusConfig) : 𝗘𝗤 ℒₛₑₜ ⪯ theory C :=
  WeakerThan.ofSubset fun _ h => Or.inl h

variable {C : CalculusConfig} {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* theory C]

include C

theorem irrefl : ∀ x : V, x ∉ x := by
  simpa [irreflexivity, models_iff] using
    (Theory.models V (theory C) (Or.inr Axiom.irrefl) : V↓[ℒₛₑₜ] ⊧ irreflexivity)

theorem choice : Valid (fun x y : V => x ∈ y) C.choiceCode :=
  (SetSyntax.models_closedFormula _).mp (Theory.models V (theory C) (Or.inr Axiom.choice))

theorem rank : Valid (fun x y : V => x ∈ y) C.rankCode :=
  (SetSyntax.models_closedFormula _).mp (Theory.models V (theory C) (Or.inr Axiom.rank))

theorem bundle {a b c : Nat} (left : c ≠ a) (right : c ≠ b) :
    Valid (fun x y : V => x ∈ y) (AX.oldBundle constructors (AX.factors constructors a b c)) :=
  (SetSyntax.models_closedFormula _).mp (Theory.models V (theory C) (Or.inr (Axiom.bundle _ _ _ left right)))

end I0_387.Source.NativeTheory
