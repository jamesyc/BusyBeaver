module
import Turing.Search.Compiler.SelectorPolicy

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic Turing.Calculus.RelationEquations.Guarded.Signature

open Turing.Compiler.Source

private def words : List (List Nat × Nat) := [([7], 17), ([3], 13)]
private def trie := PrefixTree.build (PrefixTree.sufficientFuel words) words

example : (SelectorPolicy.forPair 7 3).project trie = .arms true [.leaf 17, .leaf 13] := rfl

example : (SelectorPolicy.stream : SelectorPolicy Nat).project trie =
    .arms false [.leaf 17, .leaf 13] := rfl

example :
    ((SelectorPolicy.forPair 7 3).project trie).run
      (fun (_ : Nat) => (0, 1)) (fun x i => x == i) (fun () => 1) 2 42 = some (13, 42) := rfl
