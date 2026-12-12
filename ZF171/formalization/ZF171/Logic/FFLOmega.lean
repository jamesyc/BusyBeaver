module

public import ZF171.Internal.FFLArithmetic
public import ZF171.Logic.FoundationOmega
public import Turing.SetTheory.Omega.Peano
public import Turing.Theory.ZF.Foundation.Models.ZF

open Turing.Logic.Membership

/-! Identify the native FFL semiring on internal ω with the arithmetic carrier
used to construct set-coded finite tape histories. -/

@[expose] public section
namespace ZF171.Logic.CraigCalibration
open Turing.FirstOrder (DirectTranslation)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.OmegaInterpretation
open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.Arithmetic.Model.BinaryHistory
open scoped ZF171.FFLArithmetic
variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "A" => arithmeticTranslation.Model V
local notation "N" => FoundationOmega.Numbers V

/-- The carriers agree pointwise on underlying objects of the given ZF model. -/
noncomputable def omegaEquiv : A ≃[L_arith] N where
  toFun x := ⟨x.val, model_mem_omega x⟩
  invFun x := ⟨x.val, by simpa [DirectTranslation.Dom, arithmeticTranslation,
      Semiformula.Operator.val] using x.isNat⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' := by
    intro n f v
    apply FoundationOmega.extval
    cases f with
    | zero => exact val_zero
    | succ =>
      change ((v 0) + 1).val = succ (v 0).val
      have h1 : (1 : V) = succ (0 : V) := by simp [one_def, zero_def, succ]
      rw [val_add, val_one, h1, add_succ _ _ zero_mem_ω, Turing.OmegaInterpretation.add_zero]
    | add => exact val_add _ _
    | mul => exact val_mul _ _
  map_rel' := by intro n r; exact _root_.Empty.elim r

/-- Native evaluation of the arithmetized O'Rear refutation yields the
membership-only machine history in the same ZF model, at its own natural time. -/
theorem internalHalts_of_ffl_refutation
    (h : ZF171.FFLArithmetic.refutation.Evalb (M := A) ![]) :
    RunSemantics.InternalHalts (fun x y : V => x ∈ y) := by
  apply FoundationOmega.internalHalts_of_omega_sigma1 V (Turing.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V)
  exact (StrongHomClass.elementarilyEquivalent (L := L_arith) (omegaEquiv V)).realize_sentence
    (sigma1Halts ZF171.Verification.candidate) |>.mp (ZF171.FFLArithmetic.halts_of_refutation A h)

end ZF171.Logic.CraigCalibration
