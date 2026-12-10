module

public import Turing.SetTheory.ClassModel

@[expose] public section

namespace Turing.Logic.FirstOrder.Expanded

open Turing.SquareRepresentation

variable {V : Type}

/-- A base theory supplies the ZF axioms used by the guarded reading. -/
class GuardedArithmeticBase (E : V → V → Prop) (base : Prop) : Prop where
  toZF : base → ZFModel E

instance {E : V → V → Prop} : GuardedArithmeticBase E (ZFModel E) := ⟨id⟩
instance {E : V → V → Prop} : GuardedArithmeticBase E (ZFCModel E) := ⟨ZFCModel.zf⟩

/-- The base theory and admitted schemas used by the guarded arithmetic reading. -/
abbrev GuardedArithmeticModel (E G : V → V → Prop) (base : Prop) :=
  Turing.SetTheory.Membership.ModelWithSchemas base E (Binary E G)

/-- The guarded reading over a ZF model. -/
abbrev GuardedArithmeticAxioms (E G : V → V → Prop) := GuardedArithmeticModel E G (ZFModel E)

namespace GuardedArithmeticModel

variable {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]

theorem zf (h : GuardedArithmeticModel E G base) : ZFModel E :=
  GuardedArithmeticBase.toZF h.ordinary

/-- Read the admitted formulas in the class-relation square using the ZF operations. -/
noncomputable def squareContext (h : GuardedArithmeticModel E G base) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E G) V :=
  Expanded.squareContext h.zf h.schemas inhabited

end GuardedArithmeticModel

/-- Pure membership formulas give the guarded reading of any ordinary ZF model. -/
theorem GuardedArithmeticAxioms.from_ordinary {E : V → V → Prop} (h : ZFModel E) :
    GuardedArithmeticAxioms E (fun _ _ => False) :=
  ⟨h, h.schemas⟩

/-- Forget the stronger base theory while keeping exactly the same admitted schemas. -/
theorem ClassAxioms.toGuardedArithmeticAxioms {E G : V → V → Prop} (h : ClassAxioms E G) :
    GuardedArithmeticAxioms E G :=
  ⟨h.ordinary.zf, h.schemas⟩

theorem ClassAxioms.guarded_squareContext {E G : V → V → Prop}
    (h : ClassAxioms E G) (inhabited : Nonempty V) :
    (h.context inhabited).toSquareContext =
      GuardedArithmeticModel.squareContext h.toGuardedArithmeticAxioms inhabited :=
  rfl

end Turing.Logic.FirstOrder.Expanded
