module
import Turing.Rewriting.Encoded

set_option warningAsError true in
assert_not_imported Turing.Calculus.RelationEquations Turing.Calculus.RelationEquations.Guarded.Signature Turing.Search.Scheduler

open Turing.Rewriting Turing.Encoding.Words.Cantor in
example (t : RawTerm) :
    readTreePrefix (encodeTokens t.tokens 1) = some (t, 1) ∧
      decodeTree (encodeTokens t.tokens 1) = none ∧ decodeTree t.encode = some t := by
  have parsed :=  readTreePrefix_complete t 1
  refine ⟨parsed, ?_, decodeTree_eq_some_iff.mpr rfl⟩
  change readTreePrefix _ = _ at parsed
  simp [decodeTree, parsed]
