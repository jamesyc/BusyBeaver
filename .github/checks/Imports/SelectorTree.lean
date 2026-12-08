import Turing.Search.Compiler.SelectorTree

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic Turing.Equations.Guarded.Signature

namespace SelectorTreeConsumer

open Turing.Compiler.Source

private def readDigit (stream : List Nat) : List Nat × List Nat :=
  ([stream.headD 0], stream.tail)

private def matchesIndex (value : List Nat) (index : Nat) : Bool :=
  decide (value.headD 0 = index)

private def branching {Label : Type} (first second last : Label) : SelectorTree Label :=
  .arms false [.leaf first, .arms true [.leaf second, .leaf last]]

-- The dictionary fork inspects its own value and preserves the stream.
example {Label : Type} (a b c : Label) :
    (branching a b c).run readDigit matchesIndex (fun () => [7]) 3 [1, 42] =
      some (c, [42]) := rfl

-- The same last arm accepts values above the second stream index.
example {Label : Type} (a b c : Label) :
    (branching a b c).run readDigit matchesIndex (fun () => [0]) 3 [12, 42] =
      some (b, [42]) := rfl

example {Label : Type} (a b c : Label) :
    (branching a b c).run readDigit matchesIndex (fun () => [0]) 2 [1, 42] = none := rfl

example : (SelectorTree.arms false [] : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 3 [0, 42] = none := rfl

example : (SelectorTree.fail : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 3 [] = none := rfl

end SelectorTreeConsumer
