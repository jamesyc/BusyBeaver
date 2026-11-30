module
public import ZF192Support.Execution.Registers.Arithmetic.Compare
public meta import Mathlib.Tactic.FinCases
public import ZF192Support.Execution.Registers.Arithmetic.Transfer
public import ZF192Support.Execution.Registers.Commands.Boundary
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeMPGuard
open ZF192Support.NativeSource ZF192Support.NativeCommands ZF192Support.NativeCompare ZFR.ArithmeticRepresentation ZF192Support.MM0ModelPeano
open RegisterMachine.Source.CommandLayout
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
private theorem loadComparisonRows : NativeTransfer.Bound mpCompareSetup 2 8 := by
 constructor <;> decide +kernel
private theorem comparisonRows : NativeCompare.Bound mpCompare mpReturn := by
  constructor <;> decide +kernel

noncomputable def frame (n l t w d h:M) : Nat→M := fun j=>
 if j=0 then w else if j=1 then l else if j=2 then t else if j=3 then d else if j=6 then n else if j=7 then h else 0
lemma transfer_state (pc n l t w d h x:M) :
 NativeTransfer.transferState 2 8 (frame n l t w d h) pc t x =
 ⟨pc,![w,l,t,d,0,0,n,h,x]⟩ := by
 unfold NativeTransfer.transferState
 congr 1
 funext j
 fin_cases j <;> rfl
lemma compare_state (pc n l w d h x:M) :
 guardState (frame n l 0 w d 0) pc h x = ⟨pc,![w,l,0,d,0,0,n,h,x]⟩ := by
 simp [guardState,frame]
theorem native_mp_guard (n l t w d h:M) :
 nativeReaches (commandState (mpCompareSetup : M) n l 0 ⟨t,w,d,h⟩)
 (commandState (if t=h then (mpAccept : M) else (mpReturn : M)) n l 0 ⟨0,w,d,0⟩) := by
 have ht:=NativeTransfer.native_transfer loadComparisonRows (frame n l t w d h) t 0
 change nativeReaches _ (NativeTransfer.transferState 2 8 (frame n l t w d h) (mpCompare : M) 0 (0+t)) at ht
 rw [zero_add] at ht
 have hend : NativeTransfer.transferState 2 8 (frame n l t w d h) (mpCompare : M) 0 t = guardState (frame n l 0 w d 0) (mpCompare : M) h t := by
   unfold NativeTransfer.transferState guardState
   congr 1
   funext j
   fin_cases j <;> rfl
 rw [transfer_state,hend] at ht
 change nativeReaches (commandState (mpCompareSetup : M) n l 0 ⟨t,w,d,h⟩) _ at ht
 by_cases he:t=h
 · rw [if_pos he]
   have hc:=NativeCompare.native_guard_equal comparisonRows (frame n l 0 w d 0) h t he.symm
   rw [compare_state] at hc
   exact nativeReaches_trans ht hc
 · rw [if_neg he]
   have hc:=NativeCompare.native_guard_unequal comparisonRows (frame n l 0 w d 0) h t (Ne.symm he)
   rw [compare_state] at hc
   exact nativeReaches_trans ht hc
end ZF192Support.NativeMPGuard
