module
public import Turing.Arithmetic.OmegaZF
public import Turing.Arithmetic.OmegaContext
public import Turing.Theory.ZF.Foundation.Models.ZF

open Turing.Logic.Membership
@[expose] public section

/-! A choice-free context for the shared set constructions, on the original
membership relation of any ZF model. -/
namespace Turing.Logic.FirstOrder.ZFModel
open Turing.SquareRepresentation Expanded
variable {V : Type} {E : V → V → Prop}

noncomputable abbrev context (h : ZFModel E) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E (fun _ _ => False)) V :=
  (GuardedArithmeticModel.ofZF h).squareContext inhabited

@[simp] theorem context_mem (h : ZFModel E) (inhabited : Nonempty V) :
    (h.context inhabited).mem = E := rfl

end Turing.Logic.FirstOrder.ZFModel

namespace Turing.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.FirstOrder
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The adapter asks only for ZF; no object-theoretic Choice instance is built. -/
noncomputable def zfContext :=
  ZFModel.context (Turing.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V)
    (inferInstance : Nonempty V)

@[simp] theorem zfContext_mem : (zfContext (V := V)).mem = fun x y : V => x ∈ y := rfl

end Turing.SetTheory
