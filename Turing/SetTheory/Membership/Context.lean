module
public import Turing.Logic.SetPairs


/-! Set operations and schemas for a membership relation. The caller chooses
which binary predicates, with parameters, are admitted in each schema. -/
@[expose] public section

namespace Turing.SetTheory.Membership

open Turing.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

def Subset (E : V → V → Prop) (a b : V) : Prop := ∀ x, E x a → E x b

/-- Pairing and Union can be used independently, including in fragments weaker than ZF. -/
abbrev Pairing (E : V → V → Prop) := ∀ a b, ∃ p, Turing.SetTheory.Arithmetic.Pair E a b p
abbrev Unions (E : V → V → Prop) := ∀ a, ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

noncomputable def Pairing.pair (pairs : Pairing E) (a b : V) : V := (pairs a b).choose
theorem Pairing.mem_pair (pairs : Pairing E) (a b x : V) :
    E x (pairs.pair a b) ↔ x = a ∨ x = b := (pairs a b).choose_spec x

noncomputable def Unions.union (unions : Unions E) (a : V) : V := (unions a).choose
theorem Unions.mem_union (unions : Unions E) (a x : V) :
    E x (unions.union a) ↔ ∃ y, E y a ∧ E x y := (unions a).choose_spec x

structure Operations (E : V → V → Prop) : Prop where
  extensional : Internal.Extensional E
  emptySet : ∃ p, Turing.SetTheory.Arithmetic.Empty E p
  pairs : Pairing E
  powerSet : ∀ a, ∃ p, ∀ x, E x p ↔ Subset E x a
  unionSet : Unions E

namespace Operations

variable (ops : Operations E)

noncomputable def pair (a b : V) : V := ops.pairs.pair a b

theorem mem_pair (a b x : V) : E x (ops.pair a b) ↔ x = a ∨ x = b :=
  ops.pairs.mem_pair a b x

noncomputable def union (a : V) : V := ops.unionSet.union a

theorem mem_union (a x : V) : E x (ops.union a) ↔ ∃ y, E y a ∧ E x y :=
  ops.unionSet.mem_union a x

end Operations

/-- A well-order of an internal set: the minimum condition ranges over
the subsets which are themselves elements of the model. -/
structure WellOrderOn (E r : V → V → Prop) (a : V) : Prop where
  irrefl : ∀ x, E x a → ¬r x x
  trans : ∀ x y z, E x a → E y a → E z a → r x y → r y z → r x z
  compare : ∀ x y, E x a → E y a → r x y ∨ x = y ∨ r y x
  least : ∀ b, Subset E b a → (∃ x, E x b) → ∃ x, E x b ∧ ∀ y, E y b → x = y ∨ r x y

def ChoiceFunctions (E : V → V → Prop) : Prop :=
  ∀ family, (∀ a, E a family → ∃ x, E x a) →
    ∃ f, Turing.SetTheory.Arithmetic.FunctionOn E f family ∧ ∀ x y, E x family → Turing.SetTheory.Arithmetic.At E f x y → E y x

abbrev Separation (E : V → V → Prop) (admitted : (V → V → Prop) → Prop) : Prop :=
  ∀ r, admitted r → ∀ source anchor, ∃ output, ∀ x, E x output ↔ E x source ∧ r x anchor

abbrev Replacement (E : V → V → Prop) (admitted : (V → V → Prop) → Prop) : Prop :=
  ∀ r, admitted r → (∀ x y z, r x y → r x z → y = z) → ∀ source,
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ r x y

structure Schemas (E : V → V → Prop) (admitted : (V → V → Prop) → Prop)
    (replacementLanguage : (V → V → Prop) → Prop := admitted) : Prop where
  separation : Separation E admitted
  replacement : Replacement E replacementLanguage

/-- Restrict Separation and Replacement independently. Neither inclusion changes
the language admitted by the other schema. -/
theorem Schemas.restrict {S R S' R' : (V → V → Prop) → Prop} (schemas : Schemas E S R)
    (separationIncluded : ∀ r, S' r → S r)
    (replacementIncluded : ∀ r, R' r → R r) : Schemas E S' R' :=
  ⟨fun r h => schemas.separation r (separationIncluded r h),
    fun r h => schemas.replacement r (replacementIncluded r h)⟩

/-- A base theory and the schemas it supports in a specified language.
Interpreting a new symbol on the domain does not change either field. -/
structure ModelWithSchemas (base : Prop) (E : V → V → Prop)
    (admitted : (V → V → Prop) → Prop) (replacementLanguage : (V → V → Prop) → Prop := admitted) : Prop where
  ordinary : base
  schemas : Schemas E admitted replacementLanguage

/-- Change the base proposition without changing either schema language. -/
theorem ModelWithSchemas.mapBase {base target : Prop}
    {S R : (V → V → Prop) → Prop} (model : ModelWithSchemas base E S R)
    (map : base → target) : ModelWithSchemas target E S R :=
  ⟨map model.ordinary, model.schemas⟩

/-- Restrict either schema language while preserving the supplied base. -/
theorem ModelWithSchemas.restrict {base : Prop} {S R S' R' : (V → V → Prop) → Prop}
    (model : ModelWithSchemas base E S R)
    (separationIncluded : ∀ r, S' r → S r)
    (replacementIncluded : ∀ r, R' r → R r) : ModelWithSchemas base E S' R' :=
  ⟨model.ordinary, model.schemas.restrict separationIncluded replacementIncluded⟩

end Turing.SetTheory.Membership
