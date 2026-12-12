module
public import Turing.SetTheory.Recursion.TransitiveClosureSyntax
public import Turing.SetTheory.Coding.FormulaSyntax
public import Turing.SetTheory.Recursion.UnionHierarchySyntax

/-! First-order formulas for definable subsets and stages of the relative constructible hierarchy. -/
@[expose] public section

namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Recursion
open Turing.SetTheory.Coding.FormulaWords

def definedSubsetDef : SetTheorySemisentence 2 :=
  f“x d. ∃ word, !formulaWordDef word ∧ ∃ index ∈ !lh.dfn word, ∃ parameters,
    !tupleUniverseDef d parameters ∧ !arityDef (!succ.dfn (!lh.dfn parameters)) word index ∧
      ∀ a ∈ d, a ∈ x ↔ !satisfiesDef d word index (!seqCons.dfn parameters a)”

def definableSubsetsDef : SetTheorySemisentence 2 :=
  “result d. ∀ x, x ∈ result ↔ x ⊆ d ∧ !definedSubsetDef x d”

def relativeConstructibleBlueprint : RecursionBlueprint 1 :=
  UnionHierarchy.blueprint definableSubsetsDef

def relativeConstructibleStageDef : SetTheorySemisentence 3 :=
  “stage X α. ∃ seed base, !singleton.dfn seed X ∧ !transitiveClosureDef base seed ∧
    !relativeConstructibleBlueprint.result_dfn stage α base”

def relativeConstructibleDef : SetTheorySemisentence 2 :=
  f“X x. ∃ α, !IsOrdinal.dfn α ∧ x ∈ !relativeConstructibleStageDef X α”

end Turing.SetTheory.Classes
