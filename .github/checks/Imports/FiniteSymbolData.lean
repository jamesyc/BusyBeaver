module
import Turing.FirstOrder.FiniteSymbolTable

set_option warningAsError true in
assert_not_imported Turing.FirstOrder.FiniteSymbolTable.Arithmetic
  Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language

open Turing.FirstOrder
universe u

example {Symbol : Nat → Type u} [∀ n, DecidableEq (Symbol n)]
    (table : FiniteSymbolTable Symbol) (arity : Nat) : Encodable (Symbol arity) :=
  table.encoding arity

example (table : FiniteSymbolTable (fun _ => ULift.{1} Bool)) (arity : Nat) :
    Encodable (ULift.{1} Bool) := table.encoding arity
