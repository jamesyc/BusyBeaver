module
public import ZF192Support.Execution.Registers.Scheduler.FetchSteps
public meta import Mathlib.Tactic.FinCases

@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace ZF192Support.NativeCompare
open ZF192Support.NativeSource ZFR.ArithmeticRepresentation ZF192Support.MM0ModelPeano
open RegisterMachine.Source

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Both comparison heads perform the same test. On inequality the loop
clears register 8 first and then register 7. -/
structure Bound (base unequal : Nat) : Prop where
  range : base + 9 < programSize
  entry : program base = some (.dec 7 (base + 1) (base + 2))
  equalOrClear : program (base + 1) = some (.dec 8 (base + 10) (base + 3))
  second : program (base + 2) = some (.dec 8 (base + 4) (base + 5))
  startClear : program (base + 3) = some (.dec 8 (base + 6) (base + 7))
  zeroAgain : program (base + 4) = some (.dec 8 (base + 3) (base + 1))
  repeatCompare : program (base + 5) = some (.dec 7 (base + 1) (base + 2))
  clearLeft : program (base + 6) = some (.dec 7 (base + 8) (base + 6))
  clearRight : program (base + 7) = some (.dec 8 (base + 6) (base + 7))
  exitTest : program (base + 8) = some (.dec 8 (base + 9) (base + 10))
  exitUnequal : program (base + 9) = some (.jump unequal)

theorem Bound.valid {base unequal : Nat} (bound : Bound base unequal) (offset : Nat)
    (h : offset ≤ 9) : base + offset < programSize := by
  have := bound.range
  omega

noncomputable def guardState (ρ : Nat → M) (pc h x : M) : NativeSource.State M :=
  ⟨pc, ![ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, ρ 5, ρ 6, h, x]⟩

lemma left_zero {pc z k : Nat} (hr : pc < programSize)
    (row : program pc = some (.dec 7 z k)) (ρ : Nat → M) (x : M) :
    programStep (guardState ρ (pc : M) 0 x) (guardState ρ (z : M) 0 x) := by
  refine ⟨pc, hr, rfl, _, row, ?_⟩
  simp [NativeSource.execute, guardState, registerIndex]

lemma right_zero {pc z k : Nat} (hr : pc < programSize)
    (row : program pc = some (.dec 8 z k)) (ρ : Nat → M) (h : M) :
    programStep (guardState ρ (pc : M) h 0) (guardState ρ (z : M) h 0) := by
  refine ⟨pc, hr, rfl, _, row, ?_⟩
  simp [NativeSource.execute, guardState, registerIndex]

lemma left_succ {pc z k : Nat} (hr : pc < programSize)
    (row : program pc = some (.dec 7 z k)) (ρ : Nat → M) (h x : M) :
    programStep (guardState ρ (pc : M) (h + 1) x) (guardState ρ (k : M) h x) := by
  refine ⟨pc, hr, rfl, _, row, ?_⟩
  rw [NativeSource.execute, ite_eq_right (show
    (guardState ρ (pc : M) (h + 1) x).registers (registerIndex 7) ≠ 0 by
    change h + 1 ≠ 0
    simp)]
  congr 2
  funext j
  fin_cases j <;> simp [guardState, modelPredecessor_succ]

lemma right_succ {pc z k : Nat} (hr : pc < programSize)
    (row : program pc = some (.dec 8 z k)) (ρ : Nat → M) (h x : M) :
    programStep (guardState ρ (pc : M) h (x + 1)) (guardState ρ (k : M) h x) := by
  refine ⟨pc, hr, rfl, _, row, ?_⟩
  rw [NativeSource.execute, ite_eq_right (show
    (guardState ρ (pc : M) h (x + 1)).registers (registerIndex 8) ≠ 0 by
    change x + 1 ≠ 0
    simp)]
  congr 2
  funext j
  fin_cases j <;> simp [guardState, modelPredecessor_succ]

lemma jump {pc next : Nat} (hr : pc < programSize)
    (row : program pc = some (.jump next)) (ρ : Nat → M) (h x : M) :
    programStep (guardState ρ (pc : M) h x) (guardState ρ (next : M) h x) :=
  ⟨pc, hr, rfl, _, row, rfl⟩

variable {base unequal : Nat} (bound : Bound base unequal)
include bound

lemma head_zero (ρ : Nat → M) (pc x : M)
    (entry : pc = (base : M) ∨ pc = ((base + 5 : Nat) : M)) :
    programStep (guardState ρ pc 0 x) (guardState ρ ((base + 1 : Nat) : M) 0 x) := by
  rcases entry with rfl | rfl
  · exact left_zero (by have := bound.range; omega) bound.entry ρ x
  · exact left_zero (bound.valid 5 (by decide)) bound.repeatCompare ρ x

lemma head_succ (ρ : Nat → M) (pc h x : M)
    (entry : pc = (base : M) ∨ pc = ((base + 5 : Nat) : M)) :
    programStep (guardState ρ pc (h + 1) x) (guardState ρ ((base + 2 : Nat) : M) h x) := by
  rcases entry with rfl | rfl
  · exact left_succ (by have := bound.range; omega) bound.entry ρ h x
  · exact left_succ (bound.valid 5 (by decide)) bound.repeatCompare ρ h x

end ZF192Support.NativeCompare
