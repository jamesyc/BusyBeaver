module
public import Turing.Equations.ClassAlgebra
@[expose] public section

open Turing

namespace Turing.Logic.FirstOrder.Expanded

open Turing.SquareRepresentation

variable {V : Type}

/-- The historical ZFC expansion admits both membership and the distinguished
binary predicate in every schema. Use `ModelWithSchemas` to choose a narrower language. -/
abbrev ClassAxioms (E G : V → V → Prop) :=
  Turing.SetTheory.Membership.ModelWithSchemas (ZFCModel E) E (Binary E G)

/-- A square interprets every represented relation by an expanded formula.
This construction needs expanded schemas and the underlying ZF model. -/
noncomputable def squareContext {E G : V → V → Prop} (ordinary : ZFModel E)
    (schemas : Turing.SetTheory.Membership.Schemas E (Binary E G)) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E G) V := by
  let p := Classical.choice inhabited
  refine SquareContext.ofOperations (ClassRelation.square E G) inhabited (ordinary.operations (fun _ => p))
    (fun _ _ => Iff.rfl) (schemas.restrict ?_)
  rintro r ⟨params, phi, scope, meaning⟩
  exact (ClassRelation.binary_class phi params p scope).congr meaning

namespace ClassAxioms

variable {E G : V → V → Prop}

theorem ordinary (h : ClassAxioms E G) : ZFCModel E :=
  Turing.SetTheory.Membership.ModelWithSchemas.ordinary h

theorem separation (h : ClassAxioms E G) :
    Turing.SetTheory.Membership.Separation E (Binary E G) :=
  h.schemas.separation

theorem replacement (h : ClassAxioms E G) :
    Turing.SetTheory.Membership.Replacement E (Binary E G) :=
  h.schemas.replacement

theorem from_ordinary (h : ZFCModel E) : ClassAxioms E (fun _ _ => False) :=
  ⟨h, h.zf.schemas⟩

noncomputable def context (h : ClassAxioms E G) (inhabited : Nonempty V) :
    SetContext (ClassRelation.algebra E G) V :=
  (squareContext h.ordinary.zf h.schemas inhabited).withChoice (h.ordinary.choice (fun _ => Classical.choice inhabited))

end ClassAxioms

end Turing.Logic.FirstOrder.Expanded
