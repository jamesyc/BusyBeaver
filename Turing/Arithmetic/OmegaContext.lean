module
public import Turing.SetTheory.ClassModel

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Logic.FirstOrder.Expanded

open Turing.SquareRepresentation Turing.SetTheory.Membership

variable {V : Type}

/-- Membership operations and an internal natural-number object supplied by a
base. The class does not demand a projection to any named set theory. -/
class GuardedArithmeticBase (E : V → V → Prop) (base : Prop) : Prop where
  operations : base → Nonempty V → Operations E
  omega_exists : base → Nonempty V → ∃ w, Turing.SetTheory.Arithmetic.Omega E w

/-- Explicit capabilities are themselves a valid base. -/
instance {E : V → V → Prop} :
    GuardedArithmeticBase E (Operations E ∧ ∃ w, Turing.SetTheory.Arithmetic.Omega E w) :=
  ⟨fun h _ => h.1, fun h _ => h.2⟩

/-- The base and the independently supplied expanded schemas used by the reading. -/
abbrev GuardedArithmeticModel (E G : V → V → Prop) (base : Prop) :=
  ModelWithSchemas base E (Binary E G)

namespace GuardedArithmeticModel

variable {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]

noncomputable def squareContext (h : GuardedArithmeticModel E G base) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E G) V :=
  Expanded.squareContext (GuardedArithmeticBase.operations h.ordinary inhabited) h.schemas inhabited

end GuardedArithmeticModel
end Turing.Logic.FirstOrder.Expanded
