module
public import ZF192Support.Execution.Commands.Compiler.ModusPonens
public import ZF192Support.Execution.Commands.Scheduler.Coverage
public import ZF192Support.Execution.Commands.Scheduler.CandidateBoundary
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.ModelCommands
open ZF192Support.Internal (imp mem eqc all)
open ZF192Support.Halting (cAxiom cRule)
open ZFR.ArithmeticRepresentation ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem ctrace_compiler (p:M) (h:modelTrace cRule p) : compilerInvariant p :=
 compilerInvariant_of_closures modelCAxiom_compilable modelMP_compilable modelGen_compilable p h
/-- An internal C-trace containing the falsity code `1` makes `1` compilable. -/
theorem refutation_compilable (p:M) (hp:modelTrace cRule p) (h1:modelMember 1 p) :
 compilable (1:M) := ctrace_compiler p hp 1 h1
/-- A single internally coded AX-first candidate halts from EVERY retained
store; the candidate itself may be nonstandard. -/
theorem literalCRefutation_uniform_candidate (h:compilable (1:M)) :
 ∃candidate:M,3≤candidate ∧ ∀s:Store M,∃hist:M,
 runHistory (commandCfgCode (candidate+1) s) hist ∧ haltAt (modelListHead hist) := by
 obtain ⟨word,hw⟩ := h
 let stop:=commandCode (Command.shift (M:=M)) 0+1
 let body:=programAppend word stop
 let rest:=macroPointer (List.replicate 8 (Command.shift (M:=M))++[.mp 0]) body
 let candidate:=commandCode (.ax 0 0 0) rest
 refine ⟨candidate,ax_candidate_bound _ _ _ _,?_⟩
 intro s
 let initial:=commandCfgCode (candidate+1) s
 have hstart:modelListHead (modelListCons initial 0)=commandCfgCode (macroPointer modelPUSH body) s := by
  rw [modelListHead_cons]; rfl
 obtain ⟨phist,hpr,hpo⟩ := macro_history modelPUSH body s initial (modelListCons initial 0)
  (runHistory_singleton _) hstart
 have hphead:modelListHead phist=commandCfgCode body ⟨0,modelCantor s.t s.w,0,0⟩ := by
  cases s; simpa only [push_eval] using hpo
 obtain ⟨hist,hr,ho⟩ := hw 0 (modelCantor s.t s.w)
 obtain ⟨hreb,hend⟩ := rebase_run_result word stop ⟨0,modelCantor s.t s.w,0,0⟩
  ⟨1,modelCantor s.t s.w,0,0⟩ hist hr ho
 obtain ⟨joined,hjr,hjh⟩ := command_history_concat _ _ _ phist hreb hpr hphead
 refine ⟨joined,hjr,?_⟩
 rw [hjh]
 rcases hend with hh|he
 · exact hh
 · rw [he]
   exact ⟨0,⟨1,modelCantor s.t s.w,0,0⟩,rfl,by simp⟩
/-- A compilable falsity code reaches a halting candidate in the retained-store summary
scheduler starting at 3. Native/physical simulation is a separate obligation. -/
theorem literalCRefutation_summary_halts (h:compilable (1:M)) (store:M) :
 ModelScheduler.halts (modelCantor (3:M) store) := by
 obtain ⟨candidate,hbound,huniform⟩ := literalCRefutation_uniform_candidate h
 have hnext : 3 ≤ candidate + 1 := hbound.trans (by
   rw [add_comm candidate 1]
   exact le_add_self)
 obtain ⟨offset, he⟩ := le_iff_exists_add.mp hnext
 apply ModelScheduler.uniform_candidate_covered (3:M) offset store
 intro packed
 let s := storeDecode packed
 let n := candidate + 1
 let initial := commandCfgCode (freshPointer n) s
 have entry : initial = modelCantor (freshPointer n) packed := by
   simp only [initial, commandCfgCode, s, ModelScheduler.storeCode_decode]
 rw [← he]
 have first := runHistory_singleton initial
 cases eval : modelCommandEval .shift s with
 | none =>
   exact ⟨n, packed, modelListCons initial 0, rfl, entry ▸ first, by
     rw [modelListHead_cons]
     exact command_failure_halt .shift n s eval⟩
 | some out =>
   obtain ⟨hist, hrun, halt⟩ := huniform out
   have step := codedCommandStep_of_eval .shift n s out eval
   have shifted := runHistory_extend first (by
     simpa only [modelListHead_cons, initial, freshPointer] using step)
   obtain ⟨joined, hjoined, last⟩ :=
     command_history_concat _ _ _ _ hrun shifted (modelListHead_cons _ _)
   exact ⟨n, packed, joined, rfl, entry ▸ hjoined, last.symm ▸ halt⟩
end ZF192Support.ModelCommands
