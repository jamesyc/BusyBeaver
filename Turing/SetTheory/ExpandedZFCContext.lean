module
public import Turing.SetTheory.Membership.ExpandedZF
public import Turing.SetTheory.Square.FromClassModel
public import Turing.SetTheory.Membership.ZFC

open Turing.Logic.Membership
@[expose] public section

universe u

namespace Turing.Logic.FirstOrder.Expanded

open Turing.SquareRepresentation Turing.SetTheory.Membership

variable {V : Type u} {E G : V → V → Prop}

/-- Expand an ordinary ZFC model by the constantly false relation. -/
theorem zfcExpansion (h : ZFCModel E) :
    ModelWithSchemas (ZFCModel E) E (Binary E (fun _ _ => False)) :=
  ⟨h, h.zf.schemas⟩

end Turing.Logic.FirstOrder.Expanded

namespace Turing.SetTheory.Membership.ModelWithSchemas

open Turing.Logic.FirstOrder Turing.Logic.FirstOrder.Expanded Turing.SquareRepresentation

variable {V : Type u} {E G : V → V → Prop}

/-- The named ZFC adapter adds the model's Choice capability explicitly. -/
noncomputable def contextWithChoice
    (h : ModelWithSchemas (ZFCModel E) E (Binary E G)) (inhabited : Nonempty V) :
    SetContextWithChoice (ClassRelation.algebra E G) V :=
  (squareContext (h.ordinary.zf.operations (fun _ => Classical.choice inhabited)) h.schemas).withChoice (h.ordinary.choice (fun _ => Classical.choice inhabited))

end Turing.SetTheory.Membership.ModelWithSchemas
