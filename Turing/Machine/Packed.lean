module
public import Turing.Machine.PartialRun
public import Turing.Machine.Packed.Format
@[expose] public section

open Turing

namespace Turing.Machine.Packed

/-- Each natural encodes one side of the tape, with the closest bit least
significant. The scanned cell is the least significant bit of `right`. -/
structure Configuration where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def blank : Configuration := ⟨0, 0, 0⟩

/-- Each working state has two rows, in false then true read order. -/
structure Machine (format : RowFormat) where
  workingStates : Nat
  table : Table format

abbrev StandardMachine := Machine RowFormat.standard

/-- Use an already packed numeral as a literal transition table. -/
def Machine.ofLiteral (format : RowFormat) (workingStates bits : Nat) : Machine format :=
  ⟨workingStates, ⟨bits⟩⟩

variable {format : RowFormat}

def Machine.rowCode (m : Machine format) (state : Fin m.workingStates) (read : Bool) : Nat :=
  m.table.lookup (2 * state.val + read.toNat)

def Machine.row? (m : Machine format) (state : Nat) (read : Bool) : Option Row :=
  if active : state < m.workingStates then
    some (RowFormat.decode (m.rowCode ⟨state, active⟩ read))
  else none

def step (m : Machine format) (c : Configuration) : Option Configuration :=
  if m.workingStates ≤ c.state then none else
    let row := m.table.lookup (2 * c.state + c.right % 2)
    let written := row / 2 % 2
    let next := row / 4
    let tail := c.right / 2
    if row % 2 = 1 then
      some ⟨next, 2 * c.left + written, tail⟩
    else
      some ⟨next, c.left / 2, 4 * tail + 2 * written + c.left % 2⟩

def run (m : Machine format) : Nat → Configuration → Option Configuration
  | 0, c => some c
  | n + 1, c => match step m c with
    | some next => run m n next
    | none => none

theorem run_eq_advance (machine : Machine format) (n : Nat) (c : Configuration) :
    run machine n c = Turing.PartialRun.advance (step machine) c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run, Turing.PartialRun.advance_succ_left]
    cases step machine c with
    | none => rfl
    | some next => exact ih next

theorem run_add (machine : Machine format) (m n : Nat) (c : Configuration) :
    run machine (m + n) c = (run machine m c).bind (run machine n) := by
  change _ = (run machine m c).bind (fun next => run machine n next)
  simpa only [run_eq_advance] using Turing.PartialRun.advance_append (step machine) c m n

theorem join_run {machine : Machine format} {a b c : Configuration} {m n : Nat}
    (first : run machine m a = some b) (second : run machine n b = some c) :
    run machine (m + n) a = some c := by
  rw [run_add, first]
  exact second

/-- A successful run in the smaller table is preserved by a table that
agrees at every state read during that run. The final state may lie outside
the smaller table. -/
theorem run_extend {small : Machine format} {largeFormat : RowFormat} {large : Machine largeFormat}
    (stateBound : small.workingStates ≤ large.workingStates)
    (sameRows : ∀ (q : Nat) (active : q < small.workingStates) (b : Bool),
      large.rowCode ⟨q, Nat.lt_of_lt_of_le active stateBound⟩ b = small.rowCode ⟨q, active⟩ b)
    {n : Nat} {c d : Configuration} (h : run small n c = some d) :
    run large n c = some d := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    have hValid : c.state < small.workingStates := by
      by_cases hq : small.workingStates ≤ c.state
      · simp [run, step, hq] at h
      · omega
    have stepEq : step large c = step small c := by
      have hqSmall : ¬small.workingStates ≤ c.state := by omega
      have hqLarge : ¬large.workingStates ≤ c.state := by omega
      have row : large.table.lookup (2 * c.state + c.right % 2) =
          small.table.lookup (2 * c.state + c.right % 2) := by
        rcases Nat.mod_two_eq_zero_or_one c.right with h | h
        · simpa only [Machine.rowCode, h, Bool.toNat_false] using sameRows c.state hValid false
        · simpa only [Machine.rowCode, h, Bool.toNat_true] using sameRows c.state hValid true
      simp only [step, hqSmall, hqLarge, ↓reduceIte, row]
    rw [run, stepEq]
    rw [run] at h
    cases hs : step small c with
    | none => simp [hs] at h
    | some next =>
      apply ih
      simpa only [hs] using h

end Turing.Machine.Packed
