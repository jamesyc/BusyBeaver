module
public import ZF192Support.Execution.Registers.Arithmetic.CompareFormula

@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace ZF192Support.NativeCompare
open ZF192Support.NativeSource ZFR.ArithmeticRepresentation ZF192Support.MM0ModelPeano

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {base unequal : Nat} (bound : Bound base unequal)
include bound

theorem clearH_terminates (ρ : Nat → M) : ∀ h : M, clearH base unequal ρ h := by
  apply (clearH_certificate base unequal ρ).induction
  · exact nativeReaches_trans
      (nativeReaches_step (left_zero (bound.valid 6 (by decide)) bound.clearLeft ρ 0)) <|
      nativeReaches_trans
        (nativeReaches_step (right_zero (bound.valid 8 (by decide)) bound.exitTest ρ 0))
        (nativeReaches_step (jump (bound.valid 9 (by decide)) bound.exitUnequal ρ 0 0))
  · intro h ih
    exact nativeReaches_trans
      (nativeReaches_step (left_succ (bound.valid 6 (by decide)) bound.clearLeft ρ h 0)) ih

theorem clearX_terminates (ρ : Nat → M) : ∀ x : M, clearX base unequal ρ x := by
  apply (clearX_certificate base unequal ρ).induction
  · intro h
    exact nativeReaches_trans
      (nativeReaches_step (right_zero (bound.valid 7 (by decide)) bound.clearRight ρ h))
      (clearH_terminates bound ρ h)
  · intro x ih h
    exact nativeReaches_trans
      (nativeReaches_step (right_succ (bound.valid 7 (by decide)) bound.clearRight ρ h x)) (ih h)

private theorem clear_both (ρ : Nat → M) (h x : M) :
    nativeReaches (guardState ρ ((base + 3 : Nat) : M) h x) (guardState ρ (unequal : M) 0 0) := by
  by_cases hz : x = 0
  · subst x
    exact nativeReaches_trans
      (nativeReaches_step (right_zero (bound.valid 3 (by decide)) bound.startClear ρ h))
      (clearH_terminates bound ρ h)
  · have he : modelPredecessor x + 1 = x := modelPredecessor_of_pos x (pos_iff_ne_zero.mpr hz)
    rw [← he]
    exact nativeReaches_trans
      (nativeReaches_step (right_succ (bound.valid 3 (by decide)) bound.startClear ρ h _))
      (clearX_terminates bound ρ _ h)

theorem native_guard (ρ : Nat → M) : ∀ h : M, guardResult base unequal ρ h := by
  apply (guardResult_certificate base unequal ρ).induction
  · intro pc entry x
    constructor
    · intro eq
      subst x
      exact nativeReaches_trans (nativeReaches_step (head_zero bound ρ pc 0 entry))
        (nativeReaches_step (right_zero (bound.valid 1 (by decide)) bound.equalOrClear ρ 0))
    · intro ne
      have he : modelPredecessor x + 1 = x :=
        modelPredecessor_of_pos x (pos_iff_ne_zero.mpr (Ne.symm ne))
      rw [← he]
      exact nativeReaches_trans (nativeReaches_step (head_zero bound ρ pc _ entry)) <|
        nativeReaches_trans
          (nativeReaches_step (right_succ (bound.valid 1 (by decide)) bound.equalOrClear ρ 0 _))
          (clear_both bound ρ 0 _)
  · intro h ih pc entry x
    by_cases hz : x = 0
    · subst x
      refine ⟨fun eq => False.elim ((by simp : h + 1 ≠ (0 : M)) eq), fun _ => ?_⟩
      exact nativeReaches_trans (nativeReaches_step (head_succ bound ρ pc h 0 entry)) <|
        nativeReaches_trans
          (nativeReaches_step (right_zero (bound.valid 2 (by decide)) bound.second ρ h)) <|
        nativeReaches_trans
          (nativeReaches_step (right_zero (bound.valid 4 (by decide)) bound.zeroAgain ρ h))
          (clear_both bound ρ h 0)
    · have he : modelPredecessor x + 1 = x :=
        modelPredecessor_of_pos x (pos_iff_ne_zero.mpr hz)
      rw [← he]
      have pre := nativeReaches_trans (nativeReaches_step (head_succ bound ρ pc h _ entry))
        (nativeReaches_step (right_succ (bound.valid 2 (by decide)) bound.second ρ h (modelPredecessor x)))
      have rest := ih ((base + 5 : Nat) : M) (Or.inr rfl) (modelPredecessor x)
      constructor
      · intro eq
        exact nativeReaches_trans pre (rest.1 (add_right_cancel eq))
      · intro ne
        exact nativeReaches_trans pre (rest.2 (fun eq => ne (congrArg (fun z : M => z + 1) eq)))

lemma native_guard_equal (ρ : Nat → M) (h x : M) (he : h = x) :
    nativeReaches (guardState ρ (base : M) h x) (guardState ρ ((base + 10 : Nat) : M) 0 0) :=
  (native_guard bound ρ h (base : M) (Or.inl rfl) x).1 he

lemma native_guard_unequal (ρ : Nat → M) (h x : M) (he : h ≠ x) :
    nativeReaches (guardState ρ (base : M) h x) (guardState ρ (unequal : M) 0 0) :=
  (native_guard bound ρ h (base : M) (Or.inl rfl) x).2 he

end ZF192Support.NativeCompare
