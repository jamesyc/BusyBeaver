module
public import ZF192Support.Execution.Registers.Commands.MP.Prefix
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeMP
open ZF192Support.NativeSource ZF192Support.NativeCommands ZFR.ArithmeticRepresentation ZF192Support.ModelCommands RegisterMachine.Source
open RegisterMachine.Source.CommandLayout
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
private theorem pushResultRows : NativePush.Bound mpAccept := by
  constructor <;> constructor <;> decide +kernel

private theorem copyResultRows : NativeCopy.Bound mpCopyResult := by
  constructor <;> constructor <;> decide +kernel

lemma success (n l w d:M) : nativeReaches
 (commandState (mpAccept : M) n l 0 ⟨0,w,d,0⟩) (commandState 25 n l 0 ⟨d,modelCantor 0 w,d,0⟩) := by
 have a:=push pushResultRows n l 0 w d 0
 have b:=copy copyResultRows n l 0 (modelCantor 0 w) d 0
 rw [zero_add] at b
 exact nativeReaches_trans a (nativeReaches_trans b (resumeDispatcher n l ⟨d, modelCantor 0 w, d, 0⟩))
end ZF192Support.NativeMP
