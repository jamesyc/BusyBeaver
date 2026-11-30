module
public import ZF192Support.Execution.Registers.Arithmetic.CopyLoop
public import ZF192Support.Machine.RegisterProgram.CommandLayout
public meta import Mathlib.Tactic.FinCases

@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace ZF192Support.NativeSStage
open ZF192Support.NativeSource RegisterMachine.Source RegisterMachine.Source.CommandLayout
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private abbrev copyHead := shiftEntry + 3
private abbrev restoreHead := copyHead + 4
private abbrev markGuard := restoreHead + 3
private abbrev jumpToGuard := markGuard + 1

def stageState (ρ : Nat → M) (pc t h x : M) : State M :=
  NativeCopyLoop.state 7 2 8 ρ pc h t x

/-- The copy-loop state in the register order used by the transfer and guard. -/
theorem stageState_eq (ρ : Nat → M) (pc t h x : M) :
    stageState ρ pc t h x = ⟨pc, ![ρ 0, ρ 1, t, ρ 3, ρ 4, ρ 5, ρ 6, h, x]⟩ := by
  unfold stageState NativeCopyLoop.state
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem collectT (ρ : Nat → M) (t h x : M) :
    nativeReaches (stageState ρ (shiftEntry : M) t h x)
      (stageState ρ (copyHead : M) 0 h (x + t)) := by
  let frame := fun i => if i = 7 then h else ρ i
  have rows : NativeTransfer.Bound shiftEntry 2 8 := by constructor <;> decide +kernel
  have state_eq (pc y z : M) :
      NativeTransfer.transferState 2 8 frame pc y z = stageState ρ pc y h z := by
    rw [stageState_eq]
    unfold NativeTransfer.transferState
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [NativeTransfer.terminates, copyHead, state_eq] using
    NativeTransfer.native_transfer rows frame t x

private theorem collectH (ρ : Nat → M) (t h x : M) :
    nativeReaches (stageState ρ (copyHead : M) t h x)
      (stageState ρ (restoreHead : M) (t + h) 0 (x + h)) := by
  have rows : NativeCopyLoop.Bound copyHead 7 2 8 := by constructor <;> decide +kernel
  simpa only [NativeCopyLoop.drainTerminates, restoreHead, stageState] using
    NativeCopyLoop.drain_terminates rows ρ h t x

private theorem restoreH (ρ : Nat → M) (t h x : M) :
    nativeReaches (stageState ρ (restoreHead : M) t h x)
      (stageState ρ (markGuard : M) t (h + x) 0) := by
  let frame := fun i => if i = 2 then t else ρ i
  have rows : NativeTransfer.Bound restoreHead 8 7 := by constructor <;> decide +kernel
  have state_eq (pc y z : M) :
      NativeTransfer.transferState 8 7 frame pc y z = stageState ρ pc t z y := by
    rw [stageState_eq]
    unfold NativeTransfer.transferState
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [NativeTransfer.terminates, markGuard, state_eq] using
    NativeTransfer.native_transfer rows frame x h

private theorem enterGuard (ρ : Nat → M) (t h x : M) :
    nativeReaches (stageState ρ (markGuard : M) t h x) (stageState ρ 0 t h (x + 1)) := by
  have mark : programStep (stageState ρ (markGuard : M) t h x)
      (stageState ρ (jumpToGuard : M) t h (x + 1)) := by
    refine ⟨markGuard, by decide, rfl, .inc 8 jumpToGuard, by decide, ?_⟩
    simp only [NativeSource.execute, stageState_eq]
    congr 2
    funext j
    fin_cases j <;> rfl
  have jump : programStep (stageState ρ (jumpToGuard : M) t h (x + 1))
      (stageState ρ 0 t h (x + 1)) := by
    refine ⟨jumpToGuard, by decide, rfl, .jump 0, by decide, ?_⟩
    simp [NativeSource.execute, stageState_eq]
  exact nativeReaches_trans (nativeReaches_step mark) (nativeReaches_step jump)

/-- Place the incoming head in the formula register and compare the sum against one. -/
theorem stageForGuard (ρ : Nat → M) (t h : M) :
    nativeReaches (stageState ρ (shiftEntry : M) t h 0) (stageState ρ 0 h (t + h) 1) := by
  have first := collectT ρ t h 0
  have second := collectH ρ 0 h t
  have third := restoreH ρ h 0 (t + h)
  have last := enterGuard ρ h (t + h) 0
  rw [zero_add] at first second third last
  exact nativeReaches_trans first (nativeReaches_trans second (nativeReaches_trans third last))

end ZF192Support.NativeSStage
