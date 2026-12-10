module
public import Turing.SetTheory.Coding.UltrapowerSyntax

@[expose] public section
namespace Turing.Theory.I0.Iteration.I0Theory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding (evenOrdinalDef constructibleUltrafilterDef ultrapowerEqDef ultrapowerMemDef)
open Turing.SetTheory.Coding.ZFModel (cumulativeLevelDef relativeConstructibleDef relativeConstructibleStageDef)
open Turing.SetTheory.Coding.SetAssignments (atDef preservesSatisfactionDef)

/-- Membership in the function set `Y ^ X` asserts that `g` itself is a
function from `X` into `Y`. -/
def functionGraph : SetTheorySemisentence 3 := f“g Y X. g ∈ !function.dfn Y X”

def constructibleFunctionDef : SetTheorySemisentence 2 :=
  “X f. !relativeConstructibleDef X f ∧ ∃ values,
    !range.dfn values f ∧ !functionGraph f values X ∧ ∀ y ∈ values, !relativeConstructibleDef X y”

def ultrapowerValueDef : SetTheorySemisentence 4 :=
  “X U f y. ∃ representatives values collapse,
    f ∈ representatives ∧ !atDef collapse f y ∧ !IsTransitive.dfn values ∧
    !functionGraph collapse values representatives ∧ !range.dfn values collapse ∧
    (∀ g ∈ representatives, !constructibleFunctionDef X g) ∧
    (∀ g ∈ representatives, ∀ h ∈ representatives, ∀ u v,
      !atDef collapse g u → !atDef collapse h v →
        ((u = v ↔ !ultrapowerEqDef U g h) ∧ (u ∈ v ↔ !ultrapowerMemDef U g h))) ∧
    ∀ g ∈ representatives, ∀ h, !constructibleFunctionDef X h → !ultrapowerMemDef U h g →
      ∃ representative ∈ representatives, !ultrapowerEqDef U h representative”

def realizesUltrapowerDef : SetTheorySemisentence 2 :=
  “X U.
    (∀ f, !constructibleFunctionDef X f → ∃! y, !relativeConstructibleDef X y ∧ !ultrapowerValueDef X U f y) ∧
    (∀ y, !relativeConstructibleDef X y → ∃ f, !constructibleFunctionDef X f ∧ !ultrapowerValueDef X U f y) ∧
    ∀ f g, !constructibleFunctionDef X f → !constructibleFunctionDef X g → ∀ y z,
      !ultrapowerValueDef X U f y → !ultrapowerValueDef X U g z →
        (!relativeConstructibleDef X y ∧ !relativeConstructibleDef X z ∧
          (y = z ↔ !ultrapowerEqDef U f g) ∧ (y ∈ z ↔ !ultrapowerMemDef U f g))”

def ultrapowerEmbeddingDef : SetTheorySemisentence 4 :=
  “X U x y. !relativeConstructibleDef X x ∧ ∃ f, !constructibleFunctionDef X f ∧
    (∀ t ∈ X, !atDef f t x) ∧ !ultrapowerValueDef X U f y”

def ultrapowerRestrictionDef : SetTheorySemisentence 5 :=
  “X U source target graph. !functionGraph graph target source ∧
    ∀ x ∈ source, ∀ y, !atDef graph x y ↔ !ultrapowerEmbeddingDef X U x y”

def elementaryOnConstructibleStagesDef : SetTheorySemisentence 2 :=
  “X U. ∀ a, !IsOrdinal.dfn a → ∃ b source target graph,
    !IsOrdinal.dfn b ∧ !ultrapowerEmbeddingDef X U a b ∧
    !relativeConstructibleStageDef source X a ∧ !relativeConstructibleStageDef target X b ∧
    !ultrapowerEmbeddingDef X U source target ∧ !ultrapowerRestrictionDef X U source target graph ∧
    !preservesSatisfactionDef source target graph”

/-- The proper ultrapower formulation used for the I₀ target.
Its three graph clauses use membership in a function set. -/
def i0SetAxiom : SetTheorySentence :=
  “∃ lambda kappa lower X U graph,
    !evenOrdinalDef lambda ∧ !IsOrdinal.dfn kappa ∧ kappa ∈ lambda ∧
    !cumulativeLevelDef lower lambda ∧ (∃ upper, !succ.dfn upper lambda ∧ !cumulativeLevelDef X upper) ∧
    !constructibleUltrafilterDef X U ∧ !realizesUltrapowerDef X U ∧
    !ultrapowerEmbeddingDef X U X X ∧ !ultrapowerEmbeddingDef X U lambda lambda ∧
    ¬!ultrapowerEmbeddingDef X U kappa kappa ∧
    (∀ a ∈ kappa, !ultrapowerEmbeddingDef X U a a) ∧
    !ultrapowerRestrictionDef X U lower lower graph ∧ !relativeConstructibleDef X graph ∧
    !elementaryOnConstructibleStagesDef X U”

def zfcI0 : SetTheory := 𝗭𝗙𝗖 ∪ {i0SetAxiom}

instance : 𝗭𝗙 ⪯ zfcI0 := Entailment.WeakerThan.ofSubset fun _ h => .inl (.inl h)

section

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem functionGraph_eval (g Y X : V) : functionGraph.Evalb ![g, Y, X] ↔ g ∈ Y ^ X := by
  simp [functionGraph, function.defined.iff]

theorem functionGraph_defines :
    Defined (fun v : Fin 3 → V => v 0 ∈ v 1 ^ v 2) functionGraph :=
  .mk (IsDefinedBy.of_vec_three functionGraph_eval)

end

end Turing.Theory.I0.Iteration.I0Theory
