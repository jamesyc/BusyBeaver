module

public import Cryptids.Zf173.Core.TuringMachine
public import Turing.Machine.PartialRun

/-! Relate the upstream machine's total step on configurations to the partial
transition used by Turing's segment simulation. -/

@[expose] public section
namespace ZF171.Interop.Machine

open ZfcIndependentTm

variable {N : Nat}

/-- A step that enters a terminal configuration ends the partial run. -/
def runningStep (M : TM N) (c : Config N) : Option (Config N) :=
  let d := M.step c
  if d.IsHalted then none else some d

private theorem advance_running (M : TM N) (c : Config N) (active : ¬c.IsHalted) (n : Nat) :
    Turing.PartialRun.advance (runningStep M) c n =
      if (M.steps n c).IsHalted then none else some (M.steps n c) := by
  induction n with
  | zero => simp [active]
  | succ n ih =>
    rw [Turing.PartialRun.advance_succ, ih]
    by_cases stopped : (M.steps n c).IsHalted
    · have stillStopped := TM.isHalted_steps_mono M stopped (Nat.le_succ n)
      simp [stopped, stillStopped]
    · simp [stopped, runningStep, TM.steps_succ']

theorem haltsFrom_iff_partial (M : TM N) (c : Config N) (active : ¬c.IsHalted) :
    M.HaltsFrom c ↔ Turing.PartialRun.Halts (runningStep M) c := by
  rw [Turing.PartialRun.halts_iff_exists_none]
  apply exists_congr
  intro n
  rw [advance_running M c active n]
  by_cases stopped : (M.steps n c).IsHalted <;> simp [stopped]

/-- A total run between active configurations agrees with the partial run. -/
theorem advance_to_active (M : TM N) {c : Config N} {n : Nat}
    (start : ¬c.IsHalted) (finish : ¬(M.steps n c).IsHalted) :
    Turing.PartialRun.advance (runningStep M) c n = some (M.steps n c) :=
  (advance_running M c start n).trans (ite_eq_right finish)

end ZF171.Interop.Machine
