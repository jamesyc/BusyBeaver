module
public import ZF192Support.Execution.Registers.Scheduler.FetchLoops
@[expose] public section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeFetch
open ZF192Support.NativeSource ZFR.ArithmeticRepresentation ZF192Support.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma fetchPrefix_positive (ρ:Nat→M) (n l:M) : nativeReaches (fetchState ρ 25 n (l+1) 0) (fetchState ρ 34 n l 0) :=
 nativeReaches_trans (nativeReaches_step (fetch_step25_dec ρ n l 0)) <|
 nativeReaches_trans (nativeReaches_step (fetch_step26_jump ρ n l 0))
   (nativeReaches_step (fetch_step32_zero ρ n l 0))
noncomputable def cleanFrame (ρ:Nat→M) : Nat→M := fun i=>if i=4 ∨ i=5 then 0 else ρ i
noncomputable def fetchStart (ρ:Nat→M) (n l:M) := fetchState (cleanFrame ρ) 25 n l 0
noncomputable def fetchSelected (ρ:Nat→M) (n seed:M) : NativeSource.State M :=
 ⟨48,![ρ 0,modelUnpairRight seed,ρ 2,ρ 3,modelUnpairLeft seed,0,n,ρ 7,0]⟩
lemma fetch_decode (ρ:Nat→M) (n seed:M) :
 nativeReaches (fetchState (cleanFrame ρ) 34 n seed 0) (fetchSelected ρ n seed) := by
 let frame:Nat→M:=fun i=>if i=6 then n else cleanFrame ρ i
 have ht:=ResidualSource.native_unpair frame seed
 simpa [ResidualSource.unpairState,fetchSelected,fetchState,frame,cleanFrame] using ht
lemma native_fetch_positive (ρ:Nat→M) (n l:M) : nativeReaches (fetchStart ρ n (l+1)) (fetchSelected ρ n l) :=
 nativeReaches_trans (fetchPrefix_positive (cleanFrame ρ) n l) (fetch_decode ρ n l)
/-- A fresh fetch uses register 5 to hold the copy of the candidate. The
zero countdown takes the exit of the unpair loop, transferring that copy
directly to the residual register, with a zero command tag. -/
theorem native_fetch_fresh (ρ : Nat → M) (n : M) :
    nativeReaches (fetchStart ρ n 0) (fetchSelected ρ (n+1) (modelCantor 0 n)) := by
  let frame : Nat → M := fun i => if i = 6 then n+1 else if i = 8 then 0 else cleanFrame ρ i
  have entry : fetchStart ρ n 0 = fetchState (fetchFrame (cleanFrame ρ) 0) 25 n 0 0 := by
    simp [fetchStart, fetchState, fetchFrame, cleanFrame]
  rw [entry]
  apply nativeReaches_trans (nativeReaches_step (fetch_step25_zero (fetchFrame (cleanFrame ρ) 0) n 0 0))
  have drain := drain_terminates (cleanFrame ρ) n 0 0 0
  change nativeReaches _ (fetchState (fetchFrame (cleanFrame ρ) (0+n)) 31 0 0 (0+n)) at drain
  rw [zero_add] at drain
  apply nativeReaches_trans drain
  have restore := restore_terminates (fetchFrame (cleanFrame ρ) n) n 0 0
  change nativeReaches _ (fetchState (fetchFrame (cleanFrame ρ) n) 34 (0+n+1) 0 0) at restore
  rw [zero_add] at restore
  apply nativeReaches_trans restore
  have exitLoop : programStep (fetchState (fetchFrame (cleanFrame ρ) n) 34 (n+1) 0 0)
      (NativeTransfer.transferState 5 1 frame 42 n 0) := by
    refine ⟨34, by decide, rfl, .dec 1 42 35, by decide, ?_⟩
    rw [NativeSource.execute, ite_eq_left (show
      (fetchState (fetchFrame (cleanFrame ρ) n) 34 (n+1) 0 0).registers
        (RegisterMachine.Source.registerIndex 1) = 0 from rfl)]
    congr 2
    funext i
    fin_cases i <;> simp [fetchState, fetchFrame, NativeTransfer.transferState, frame, cleanFrame]
  apply nativeReaches_trans (nativeReaches_step exitLoop)
  have copy : NativeTransfer.Bound 42 5 1 := by constructor <;> decide +kernel
  have moved := NativeTransfer.native_transfer copy frame n 0
  change nativeReaches _ (NativeTransfer.transferState 5 1 frame 45 0 (0+n)) at moved
  rw [zero_add] at moved
  apply nativeReaches_trans moved
  have tag : NativeTransfer.Bound 45 8 4 := by constructor <;> decide +kernel
  have skipTag := NativeTransfer.step_zero tag (fun i => if i = 1 then n else frame i) 0
  have startTag : NativeTransfer.transferState 8 4 (fun i => if i = 1 then n else frame i)
      (45:M) 0 0 = NativeTransfer.transferState 5 1 frame 45 0 n := by
    unfold NativeTransfer.transferState
    congr 1
    funext i
    fin_cases i <;> simp [frame, cleanFrame]
  have endTag : NativeTransfer.transferState 8 4 (fun i => if i = 1 then n else frame i)
      (48:M) 0 0 = fetchSelected ρ (n+1) (modelCantor 0 n) := by
    simp only [NativeTransfer.transferState, fetchSelected, modelUnpairLeft_pair, modelUnpairRight_pair]
    congr 1
    funext i
    fin_cases i <;> simp [frame, cleanFrame]
  exact nativeReaches_step (by simpa only [Nat.reduceAdd, Nat.cast_ofNat, startTag, endTag] using skipTag)
end ZF192Support.NativeFetch
