module
public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import Turing.SetTheory.Classes.FoundationSatisfaction
public import Turing.SetTheory.Recursion.FoundationSyntax

/-! First-order formulas for definable subsets and stages of the relative constructible hierarchy. -/
@[expose] public section

namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Recursion

def definedSubsetDef : SetTheorySemisentence 2 :=
  f“x d. ∃ word, !formulaWordDef word ∧ ∃ index ∈ !lh.dfn word, ∃ parameters,
    !tupleUniverseDef d parameters ∧ !arityDef (!succ.dfn (!lh.dfn parameters)) word index ∧
      ∀ a ∈ d, a ∈ x ↔ !satisfiesDef d word index (!seqCons.dfn parameters a)”

def definableSubsetsDef : SetTheorySemisentence 2 :=
  “result d. ∀ x, x ∈ result ↔ x ⊆ d ∧ !definedSubsetDef x d”

def constructibleStepDef : SetTheorySemisentence 3 :=
  “result history base. ∃ length pred,
    !lh.dfn length history ∧ !sUnion.dfn pred length ∧
      ((!isEmpty length ∧ result = base) ∨
       (¬!isEmpty length ∧ !succ.dfn length pred ∧
        ∃ prior, !znth.dfn prior history pred ∧ !definableSubsetsDef result prior) ∨
       (¬!isEmpty length ∧ ¬!succ.dfn length pred ∧
        ∃ values, !range.dfn values history ∧ !sUnion.dfn result values))”

def relativeConstructibleBlueprint : RecursionBlueprint 1 where
  graph := constructibleStepDef

def relativeConstructibleStageDef : SetTheorySemisentence 3 :=
  “stage X α. ∃ seed base, !singleton.dfn seed X ∧ !TransitiveClosure.transClosure.dfn base seed ∧
    !relativeConstructibleBlueprint.result_dfn stage α base”

def relativeConstructibleDef : SetTheorySemisentence 2 :=
  f“X x. ∃ α, !IsOrdinal.dfn α ∧ x ∈ !relativeConstructibleStageDef X α”

end Turing.SetTheory.Classes
