module
public import Std

@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX

/-- A finite axiom prefix, in stack order: its head is the new top.
The empty prefix leaves the incoming top and stack unchanged. -/
structure ExtraAxioms (A : Type u) where
  entries : List A

namespace ExtraAxioms

/-- Insert a finite prefix using the caller's stack pairing operation. -/
def prepend (E : ExtraAxioms A) (pair : A → A → A) (top stack : A) : A × A :=
  match E.entries with
  | [] => (top, stack)
  | first :: rest => (first, rest.foldr pair (pair top stack))

theorem pair_prepend (E : ExtraAxioms A) (pair : A → A → A) (top stack : A) :
    pair (E.prepend pair top stack).1 (E.prepend pair top stack).2 =
      E.entries.foldr pair (pair top stack) := by
  cases E with
  | mk entries => cases entries <;> rfl

end ExtraAxioms
end Turing.Calculus.CGB2.BeforeAX
