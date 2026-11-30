module
public import I0469.ProgramInterpreter
public import I0451.Logic.Scheduler

@[expose] public section
namespace PalomarI0469.SchedulerSimulation
open PalomarI0469.Runtime I0451.Logic

def Stops (s : ProgramState) : Prop :=
  ∃ n t, runProgram n s = some t ∧ execute t = some none

private theorem stops_after {s t : ProgramState} {n : Nat}
    (advance : runProgram n s = some t) (halt : Stops t) : Stops s := by
  obtain ⟨m, last, run, endRun⟩ := halt
  exact ⟨n + m, last, by simpa only [runProgram_add, advance, Option.bind_some] using run, endRun⟩

private theorem before_halt {s t last : ProgramState} {n m : Nat}
    (advance : runProgram n s = some t) (arrive : runProgram m s = some last)
    (halt : execute last = some none) : n ≤ m := by
  apply Nat.le_of_not_gt
  intro longer
  obtain ⟨k, same⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt longer)
  have length : n = m + (k + 1) := by omega
  rw [length, runProgram_add, arrive] at advance
  simp [runProgram, halt] at advance

def iterate {S : Type} (step : S → Option S) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (step s).bind (iterate step n)

/-- A scheduler command either stops the interpreter or takes a nonempty
finite run to the next matching boundary. -/
def Simulates {S : Type} (step : S → Option S) (view : ProgramState → S → Prop) : Prop :=
  ∀ f s, view f s → match step s with
    | none => Stops f
    | some t => ∃ n next, 0 < n ∧ runProgram n f = some next ∧ view next t

/-- Determinism and strict advance transfer both directions of halting
from the exact register interpreter to its scheduler. -/
theorem stops_iff_iterate {S : Type} {move : S → Option S}
    {view : ProgramState → S → Prop} (commands : Simulates move view)
    {f : ProgramState} {s : S} (atStart : view f s) : Stops f ↔ ∃ n, iterate move n s = none := by
  constructor
  · rintro ⟨n, last, trace, stop⟩
    induction n using Nat.strongRecOn generalizing f s with
    | ind n ih =>
      cases step : move s with
      | none => exact ⟨1, by simp [iterate, step]⟩
      | some t =>
        have command := commands f s atStart
        rw [step] at command
        obtain ⟨m, next, positive, advances, nextView⟩ := command
        have room := before_halt advances trace stop
        obtain ⟨remaining, length⟩ := Nat.exists_eq_add_of_le room
        rw [length, runProgram_add, advances] at trace
        obtain ⟨ticks, ran⟩ := ih remaining (by omega) nextView (by simpa using trace)
        exact ⟨ticks + 1, by simp [iterate, step, ran]⟩
  · rintro ⟨ticks, halted⟩
    induction ticks generalizing f s with
    | zero => simp [iterate] at halted
    | succ ticks ih =>
      have command := commands f s atStart
      cases step : move s with
      | none => simpa [step] using command
      | some t =>
        rw [step] at command
        obtain ⟨n, next, _, advances, nextView⟩ := command
        exact stops_after advances (ih nextView (by simpa [iterate, step] using halted))

def Implements {Store : Type} (exec : CommandEval Store)
    (view : ProgramState → SearchState Store → Prop) : Prop := Simulates (SearchState.step exec) view

private theorem search_run {Store : Type} (exec : CommandEval Store) (n : Nat) (s : SearchState Store) :
    iterate (SearchState.step exec) n s = s.run exec n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases step : s.step exec <;> simp [iterate, SearchState.run, step, ih]

theorem stops_iff_search {Store : Type} {exec : CommandEval Store}
    {view : ProgramState → SearchState Store → Prop} (commands : Implements exec view)
    {f : ProgramState} {s : SearchState Store} (atStart : view f s) : Stops f ↔ SearchHalts exec s := by
  simpa only [SearchHalts, search_run] using stops_iff_iterate commands atStart

end PalomarI0469.SchedulerSimulation
