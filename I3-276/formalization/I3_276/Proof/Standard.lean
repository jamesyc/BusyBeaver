module
public import I3_276.Search.SourceHalting
public import I3_276.Search.SchedulerSimulation
public import I3_276.Search.ConcreteLayout
public import I3_276.Proof.Positive

open Turing.Logic.Membership
@[expose] public section

open I3_276.Shared

open Turing
namespace I3_276
open Turing.Calculus.RelationEquations Turing.Machine.Packed Turing.Logic.FirstOrder

/-- Exact equivalence for the attached table on the standard blank tape. -/
theorem shared_nonhalting_iff_consistency : (¬ Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank) ↔ Theory.Consistent := by
  have run := Search.scheduler_simulates Search.concrete_layout (⟨0,0,0⟩ : Enumeration.State) 0
  have zero : (Search.withScratch ⟨0,0,0⟩ 0).store = fun _ => 0 :=
    Turing.Equational.SearchProgram.Scheduler.store_initial
  unfold Search.entryState at run
  rw [zero] at run
  exact (not_congr (Search.literal_iff_source.trans run)).trans Enumeration.nontermination_iff_consistency

theorem halting_unprovable (h : Theory.ArithmeticSigma1Sound) : ¬ Theory.Provable haltingSentence :=
  halting_unprovable_of_nonhalting h (shared_nonhalting_iff_consistency.mpr (Turing.Logic.FirstOrder.sigmaReading.consistent_of_soundness Turing.Theory.I3.ZFCI3Axiom h))

end I3_276
