module
public import Turing.Machine.Packed
public import Turing.Machine.Simulation

open Turing.Machine.Simulation (Terminates)
@[expose] public section

open Turing

namespace Turing.Machine.Packed

variable {format : RowFormat}

/-- A terminal configuration reached after finitely many literal steps. -/
def HaltsFrom (m : Machine format) (c : Configuration) : Prop :=
  ∃ n terminal, run m n c = some terminal ∧ step m terminal = none

theorem halts_iff_terminates (m : Machine format) (c : Configuration) :
    HaltsFrom m c ↔ Terminates (step m) c := by
  simpa only [HaltsFrom, PartialRun.Halts, run_eq_advance] using
    (Simulation.Terminates.iff_halts (step m) c).symm

theorem halts_after_run {m : Machine format} {n : Nat} {c d : Configuration}
    (h : run m n c = some d) : HaltsFrom m c ↔ HaltsFrom m d := by
  induction n generalizing c with
  | zero =>
    change some c = some d at h
    cases h
    exact Iff.rfl
  | succ n ih =>
    rw [run] at h
    cases hs : step m c with
    | none => simp [hs] at h
    | some next =>
      have hTail : run m n next = some d := by simpa only [hs] using h
      refine Iff.trans ?_ (ih hTail)
      rw [halts_iff_terminates, halts_iff_terminates]
      constructor
      · intro terminates
        cases terminates with
        | stop e => rw [hs] at e; contradiction
        | advance e hNext =>
          rw [hs] at e
          cases e
          exact hNext
      · exact .advance hs

/-- Contracts for a register-step interpreter. The frame relation admits
different physical encodings of the same source state, including different
padding or tape outside the active frame. -/
structure RunSimulation {State : Type u} (next : State → Option State) (m : Machine format)
    (frame : State → Configuration → Prop) : Prop where
  halt : ∀ {s c}, frame s c → next s = none → HaltsFrom m c
  advance : ∀ {s t c}, frame s c → next s = some t →
    ∃ n d, 0 < n ∧ run m n c = some d ∧ frame t d

namespace RunSimulation

variable {State : Type u} {next : State → Option State} {m : Machine format}
variable {frame : State → Configuration → Prop}

/-- Use the packed evaluator to discharge the representation-independent segment contract. -/
theorem toSegments (sim : RunSimulation next m frame) :
    Simulation.SegmentSimulation next (step m) frame where
  halt h stop := by
    obtain ⟨n, d, run, done⟩ := sim.halt h stop
    exact ⟨n, d, (run_eq_advance _ _ _).symm.trans run, done⟩
  advance h nextStep := by
    obtain ⟨n, d, pos, run, hf⟩ := sim.advance h nextStep
    exact ⟨n, d, pos, (run_eq_advance _ _ _).symm.trans run, hf⟩

theorem halts_iff (sim : RunSimulation next m frame) {s c} (hf : frame s c) :
    HaltsFrom m c ↔ PartialRun.Halts next s := by
  simpa only [HaltsFrom, PartialRun.Halts, run_eq_advance] using sim.toSegments.halts_iff hf

end RunSimulation
end Turing.Machine.Packed
