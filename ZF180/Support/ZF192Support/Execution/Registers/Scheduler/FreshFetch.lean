module
public import ZF192Support.Execution.Registers.Scheduler.CommandHistory
public import ZF192Support.Execution.Commands.Scheduler.CandidateBoundary
@[expose] public section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeCommands
open ZF192Support.NativeSource ZF192Support.NativeFetch ZF192Support.ModelCommands ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem fresh_fetch (n : M) (s : Store M) :
    nativeReaches (commandState 25 n 0 0 s) (bodyEntry .shift (n+1) n s) := by
  have ht := nativeReaches_trans (native_fetch_fresh (commandFrame s) n)
    (selected_dispatch (commandFrame s) (n+1) (modelCantor 0 n))
  have hp0 : modelPredecessor (0:M) = 0 := by
    symm
    apply (predecessorGraph_value _ _).mp
    exact (predecessorGraph_eval _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  simpa [fetchStart, fetchState, cleanFrame, commandFrame, commandState, commandEntry,
    bodyEntry, modelUnpairLeft_pair, modelUnpairRight_pair, dispatchTarget, hp0] using ht

lemma fresh_fields {c : Command M} {tail n : M}
    (h : commandCode c tail + 1 = freshPointer n) : c = .shift ∧ tail = n := by
  change commandCode c tail + 1 = commandCode .shift n + 1 at h
  have he := congrArg parseCommand (add_right_cancel h)
  simp only [parseCommand_code] at he
  exact Prod.mk.inj he

lemma fresh_first_step (hc : successBodyContract (M:=M)) (candidate : M) (s : Store M)
    {after : M} (hs : codedCommandStep (commandCfgCode (freshPointer candidate) s) after) :
    nativeReaches (commandState 25 candidate 0 0 s) (liftState (candidate+1) after) := by
  obtain ⟨c, tail, old, out, hb, rfl, he⟩ := hs
  have hp := congrArg modelUnpairLeft hb
  have hv := congrArg modelUnpairRight hb
  simp only [commandCfgCode, modelUnpairLeft_pair, modelUnpairRight_pair] at hp hv
  obtain ⟨hcmd, htail⟩ := fresh_fields hp.symm
  subst c
  subst tail
  have hold : s = old := storeCode_injective hv
  subst old
  rw [liftState_cfg]
  exact nativeReaches_trans (fresh_fetch candidate s) (hc .shift (candidate + 1) candidate s out he)
end ZF192Support.NativeCommands
