module
public import I3_276.Calibration.ModelSourceStep
public import I3_276.Proof.ModelAssembly
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276
open Turing.Compiler
open Turing.Equational.SearchProgram
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- The verified literal table supplies the model-finite register simulation
and the all-zero entry required by the proof-search scheduler. -/
theorem modelBackend_of_decoder (sound : Search.DecoderCorrect) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : ModelBackend M := by
  refine ⟨Search.ModelStep.At, Search.ModelStep.codeMachine sound, ?_⟩
  have eq : schedulerCode (0 : M) 0 0 0 = Store.code (fun _ : Register => (0 : M)) := by
    unfold schedulerCode Scheduler.store
    congr 1
    funext r
    simp [Store.set]
  rw [eq]
  exact Search.ModelStep.scheduler

end I3_276
