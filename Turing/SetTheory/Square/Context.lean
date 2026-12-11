module
public import Turing.SetTheory.Square.SquareParameters
public import Turing.SetTheory.Membership.Context

open Turing.Logic.Membership
@[expose] public section

namespace Turing.SquareRepresentation

open Turing.Calculus.RelationEquations Turing.Logic.FirstOrder

variable {A Point : Type} {M : Algebra A} {S : SquareRepresentation M Point}

/-- Binary predicates in the represented language, with finitely many point parameters. -/
def BinaryFormula (S : SquareRepresentation M Point) (r : Point → Point → Prop) : Prop :=
  ∃ (params : List Point) (p : RelationFormula A), p.Bound (params.length + 2) ∧
    ∀ x y, RelationFormula.eval S p (parameterEnv params x y) ↔ r x y

/-- A represented membership universe with set operations and schemas for the
relations expressible in its square. Choice is a separate capability. -/
structure SquareContext (M : Algebra A) (Point : Type) where
  square : SquareRepresentation M Point
  inhabited : Nonempty Point
  extensional : Internal.Extensional (square.rel (M.constant .E))
  emptySet : ∃ p, Turing.SetTheory.Arithmetic.Empty (square.rel (M.constant .E)) p
  pairs : ∀ a b, ∃ p, Turing.SetTheory.Arithmetic.Pair (square.rel (M.constant .E)) a b p
  powerSet : ∀ a, ∃ p, ∀ x, square.rel (M.constant .E) x p ↔
    ∀ z, square.rel (M.constant .E) z x → square.rel (M.constant .E) z a
  unionSet : ∀ a, ∃ u, ∀ x, square.rel (M.constant .E) x u ↔
    ∃ y, square.rel (M.constant .E) y a ∧ square.rel (M.constant .E) x y
  subsetRel : ∀ a b, square.rel (M.constant .T) a b ↔
    ∀ x, square.rel (M.constant .E) x a → square.rel (M.constant .E) x b
  separates : ∀ (params : List Point) (formula : RelationFormula A),
    formula.Bound (params.length + 2) → ∀ input anchor,
    ∃ output, ∀ x, square.rel (M.constant .E) x output ↔
      square.rel (M.constant .E) x input ∧ RelationFormula.eval square formula (parameterEnv params x anchor)
  replaces : ∀ (params : List Point) (formula : RelationFormula A),
    formula.Bound (params.length + 2) →
    (∀ x y z, RelationFormula.eval square formula (parameterEnv params x y) →
      RelationFormula.eval square formula (parameterEnv params x z) → y = z) →
    ∀ input, ∃ output, ∀ y, square.rel (M.constant .E) y output ↔
      ∃ x, square.rel (M.constant .E) x input ∧ RelationFormula.eval square formula (parameterEnv params x y)

abbrev SquareContext.mem (N : SquareContext M Point) := N.square.rel (M.constant .E)

theorem SquareContext.operations (N : SquareContext M Point) : Turing.SetTheory.Membership.Operations N.mem :=
  ⟨N.extensional, N.emptySet, N.pairs, N.powerSet, N.unionSet⟩

theorem SquareContext.schemas (N : SquareContext M Point) :
    Turing.SetTheory.Membership.Schemas N.mem (BinaryFormula N.square) := by
    constructor
    · rintro r ⟨params, f, scope, meaning⟩ source anchor
      obtain ⟨t, ht⟩ := N.separates params f scope source anchor
      exact ⟨t, fun x => (ht x).trans (and_congr_right fun _ => meaning x anchor)⟩
    · rintro r ⟨params, f, scope, meaning⟩ functional source
      obtain ⟨t, ht⟩ := N.replaces params f scope
        (fun x y z hy hz => functional x y z ((meaning x y).mp hy) ((meaning x z).mp hz)) source
      exact ⟨t, fun y => (ht y).trans (exists_congr fun x => and_congr_right fun _ => meaning x y)⟩

/-- Construct a represented universe from the membership interfaces. -/
def SquareContext.ofOperations (square : SquareRepresentation M Point) (inhabited : Nonempty Point)
    (ops : Turing.SetTheory.Membership.Operations (square.rel (M.constant .E)))
    (subsetRel : ∀ a b, square.rel (M.constant .T) a b ↔
      Turing.SetTheory.Membership.Subset (square.rel (M.constant .E)) a b)
    (schemas : Turing.SetTheory.Membership.Schemas (square.rel (M.constant .E)) (BinaryFormula square)) :
    SquareContext M Point where
  square := square
  inhabited := inhabited
  extensional := ops.extensional
  emptySet := ops.emptySet
  pairs := ops.pairs
  powerSet := ops.powerSet
  unionSet := ops.unionSet
  subsetRel := subsetRel
  separates := fun params p hp => schemas.separation _ ⟨params, p, hp, fun _ _ => Iff.rfl⟩
  replaces := fun params p hp => schemas.replacement _ ⟨params, p, hp, fun _ _ => Iff.rfl⟩

/-- A represented universe together with the explicit internal Choice capability. -/
structure SetContextWithChoice (M : Algebra A) (Point : Type) extends SquareContext M Point where
  choiceSet : Turing.SetTheory.Membership.ChoiceFunctions (square.rel (M.constant .E))


instance : Coe (SetContextWithChoice M Point) (SquareContext M Point) := ⟨SetContextWithChoice.toSquareContext⟩

def SquareContext.withChoice (N : SquareContext M Point)
    (choice : Turing.SetTheory.Membership.ChoiceFunctions N.mem) : SetContextWithChoice M Point := ⟨N, choice⟩


end Turing.SquareRepresentation
