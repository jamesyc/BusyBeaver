module
public import ZF192Support.Execution.Registers.Commands.Boundary
public import ZF192Support.Execution.Registers.Arithmetic.UnpairLoop
public meta import Mathlib.Tactic.FinCases
public import ZF192Support.Execution.Registers.Arithmetic.Push
public import ZF192Support.Execution.Registers.Arithmetic.Copy
public import ZF192Support.Execution.Registers.Arithmetic.Cons
@[expose] public section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeMP
open ZF192Support.Internal (imp mem eqc all)
open RegisterMachine.Source.CommandLayout
open ZF192Support.NativeSource ZF192Support.NativeCommands ZFR.ArithmeticRepresentation ZF192Support.ModelCommands
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def frame (n l d h:M) : Nat→M := fun i=>if i=1 then l else if i=3 then d else if i=6 then n else if i=7 then h else 0
lemma push {base:Nat} (hb:NativePush.Bound base) (n l t w d h:M) :
 nativeReaches (commandState (base:M) n l 0 ⟨t,w,d,h⟩)
 (commandState ((base+19:Nat):M) n l 0 ⟨0,modelCantor t w,d,h⟩) := by
 have ht:=NativePush.native_push hb (frame n l d h) t w
 simpa [NativePair.pairState,commandState,frame] using ht
lemma copy {base:Nat} (hb:NativeCopy.Bound base) (n l t w d h:M) :
 nativeReaches (commandState (base:M) n l 0 ⟨t,w,d,h⟩)
 (commandState ((base+7:Nat):M) n l 0 ⟨t+d,w,d,h⟩) := by
 let f:Nat→M:=fun i=>if i=0 then w else frame n l d h i
 have ht:=NativeCopy.native_copy hb f d t
 simpa [NativeCopy.drainState,commandState,frame,f] using ht
private theorem savePremiseRows : NativePush.Bound mpFieldEnd := by
  constructor <;> constructor <;> decide +kernel

private theorem copyArgumentRows : NativeCopy.Bound mpCopyArgument := by
  constructor <;> constructor <;> decide +kernel

private theorem popPremiseRows : NativePop.Bound mpCons := by
  constructor <;> first | decide +kernel | (constructor <;> decide +kernel)

private theorem encodeImplicationRows : NativeTimesFour.Bound (mpCons + 21) := by
  constructor <;> decide +kernel

private theorem mpConsPairRows : NativePair.Bound (mpCons + 11) := by
  constructor <;> decide +kernel

lemma cons (n l t w d h:M) :
 nativeReaches (commandState (mpCons : M) n l 0 ⟨t,w,d,h⟩)
 (commandState (mpCompareSetup : M) n l 0 ⟨imp (modelUnpairLeft w) t,modelUnpairRight w,d,h⟩) := by
 change nativeReaches (commandState 4284 n l 0 ⟨t,w,d,h⟩)
   (commandState 4311 n l 0 ⟨imp (modelUnpairLeft w) t,modelUnpairRight w,d,h⟩)
 have ht := NativeCons.native_cons (base := 4284) popPremiseRows
   mpConsPairRows encodeImplicationRows (frame n l d h) t w
 simpa [NativePair.pairState,commandState,frame,modelImp_value] using ht
private theorem field (n t w d h l : M) :
    nativeReaches (commandState (mpEntry : M) n l 0 ⟨t, w, d, h⟩)
      (commandState (mpFieldEnd : M) n (modelUnpairRight l) 0
        ⟨t, w, d + modelUnpairLeft l, h⟩) := by
  let registers : Nat → M := fun i => if i = 0 then w else if i = 2 then t else frame n l d h i
  have loopRows : NativeUnpair.Bound mpEntry 1 := by
    constructor <;> first | decide +kernel | (constructor <;> decide +kernel)
  have restorePointer : NativeTransfer.Bound (mpEntry + 8) 5 1 := by
    constructor <;> decide +kernel
  have addArgument : NativeTransfer.Bound (mpEntry + 11) 8 3 := by
    constructor <;> decide +kernel
  have state_eq (pc pointer offset : M) :
      NativeUnpair.state 1 (NativeUnpair.withAccumulator 3 registers offset) pc pointer 0 0 =
        commandState pc n pointer 0 ⟨t, w, offset, h⟩ := by
    unfold NativeUnpair.state commandState
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [state_eq, mpFieldEnd] using
    NativeUnpair.unpair_add (dest := (3 : Fin 9)) loopRows
      (by decide) (by decide) restorePointer addArgument registers l d

lemma pre_guard (n l t w d h:M) :
 nativeReaches (commandState (mpFieldEnd : M) n l 0 ⟨t,w,d,h⟩)
 (commandState (mpCompareSetup : M) n l 0 ⟨imp t d,w,d,h⟩) := by
 have a:=push savePremiseRows n l t w d h
 have b:=copy copyArgumentRows n l 0 (modelCantor t w) d h
 rw [zero_add] at b
 have c:=cons n l d (modelCantor t w) d h
 rw [modelUnpairLeft_pair,modelUnpairRight_pair] at c
 exact nativeReaches_trans a (nativeReaches_trans b c)
/-- Native MP field+constructor prefix, through the comparison setup. -/
theorem native_mp_prefix (n tail t w d h x:M) :
 nativeReaches (bodyEntry (.mp x) n tail ⟨t,w,d,h⟩)
 (commandState (mpCompareSetup : M) n tail 0 ⟨imp t (d+x),w,d+x,h⟩) := by
 have a:=field n t w d h (modelCantor x tail)
 rw [modelUnpairLeft_pair,modelUnpairRight_pair] at a
 exact nativeReaches_trans a (pre_guard n tail t w (d+x) h)
end ZF192Support.NativeMP
