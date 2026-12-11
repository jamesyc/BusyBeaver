module
public import Turing.Machine.Offset.Window

@[expose] public section
namespace Turing.Machine.Offset.Window

/-- Walk until a designated state or the right edge of the known tape. Keeping
the tape halves as arguments lets the kernel reduce long walks without building
an intermediate window and an option at every transitionCode. -/
def runUntil (table : Table) (stopState : Nat → Bool) (fuel : Nat) (w : Window) : Option Window :=
  loop fuel w.state w.left w.right
where
  loop : Nat → Nat → List Bool → List Bool → Option Window
    | 0, q, l, r => if stopState q || r.isEmpty then some ⟨q,l,r⟩ else none
    | n+1, q, l, r =>
      if stopState q then some ⟨q,l,r⟩ else
      match r with
      | [] => some ⟨q,l,[]⟩
      | b :: rs =>
        match rowFast table q b with
        | 0 => none
        | code+1 =>
          if bit (code/2) then loop n (code/4) (bit code :: l) rs else
          match l with
          | [] => none
          | x :: xs => loop n (code/4) xs (x :: bit code :: rs)

/-- A right edge returns a usable boundary, while a missing left cell blocks a move. -/
inductive WalkOutcome where
  | stopped (window : Window)
  | rightEdge (window : Window)
  | leftEdge (window : Window)
  | fuelExhausted (window : Window)
  | halted (window : Window)
  deriving Repr

def WalkOutcome.forget : WalkOutcome → Option Window
  | .stopped w | .rightEdge w => some w
  | _ => none

/-- Inspect the initial window and at most `fuel` transitions, reporting why the walk ended. -/
def runUntilDiagnostic (table : Table) (stopState : Nat → Bool) : Nat → Window → WalkOutcome
  | 0, w => if stopState w.state then .stopped w
    else if w.right.isEmpty then .rightEdge w else .fuelExhausted w
  | fuel + 1, w =>
    if stopState w.state then .stopped w else
    match w.right with
    | [] => .rightEdge w
    | b :: rs =>
      match rowFast table w.state b with
      | 0 => .halted w
      | code + 1 =>
        if bit (code / 2) then runUntilDiagnostic table stopState fuel ⟨code / 4, bit code :: w.left, rs⟩
        else match w.left with
        | [] => .leftEdge w
        | x :: xs => runUntilDiagnostic table stopState fuel ⟨code / 4, xs, x :: bit code :: rs⟩

theorem runUntilDiagnostic_forget (table : Table) (stopState : Nat → Bool) (fuel : Nat) (w : Window) :
    (runUntilDiagnostic table stopState fuel w).forget = runUntil table stopState fuel w := by
  induction fuel generalizing w with
  | zero =>
    rcases w with ⟨q, l, r⟩
    cases stop : stopState q <;> cases r <;>
      simp [runUntilDiagnostic, runUntil, runUntil.loop, WalkOutcome.forget, stop]
  | succ fuel ih =>
    rcases w with ⟨q, l, r⟩
    cases stop : stopState q
    · cases r with
      | nil => simp [runUntilDiagnostic, runUntil, runUntil.loop, WalkOutcome.forget, stop]
      | cons b rs =>
        cases row : rowFast table q b with
        | zero => simp [runUntilDiagnostic, runUntil, runUntil.loop, WalkOutcome.forget, stop, row]
        | succ code =>
          cases move : bit (code / 2)
          · cases l with
            | nil => simp [runUntilDiagnostic, runUntil, runUntil.loop, WalkOutcome.forget, stop, row, move]
            | cons x xs =>
              simpa [runUntilDiagnostic, runUntil, runUntil.loop, stop, row, move] using
                ih ⟨code / 4, xs, x :: bit code :: rs⟩
          · simpa [runUntilDiagnostic, runUntil, runUntil.loop, stop, row, move] using
              ih ⟨code / 4, bit code :: l, rs⟩
    · simp [runUntilDiagnostic, runUntil, runUntil.loop, WalkOutcome.forget, stop]

/-- A successful bounded walk gives an exact run of the ordinary window semantics. -/
theorem runUntil_sound {table : Table} {stopState : Nat → Bool} {fuel : Nat} {w v : Window}
    (h : runUntil table stopState fuel w = some v) :
    ∃ n ≤ fuel, run table n w = some v := by
  induction fuel generalizing w with
  | zero =>
    rcases w with ⟨q,l,r⟩
    simp only [runUntil, runUntil.loop] at h
    split at h
    · exact ⟨0, Nat.le_refl _, h⟩
    · contradiction
  | succ fuel ih =>
    rcases w with ⟨q,l,r⟩
    have advance {y : Window} (step : Window.step table ⟨q,l,r⟩ = some y)
        (rest : runUntil table stopState fuel y = some v) :
        ∃ n ≤ fuel+1, run table n ⟨q,l,r⟩ = some v := by
      obtain ⟨n, bound, ran⟩ := ih rest
      exact ⟨n+1, Nat.succ_le_succ bound, by rw [run, step]; exact ran⟩
    simp only [runUntil, runUntil.loop] at h
    split at h
    · exact ⟨0, Nat.zero_le _, h⟩
    · cases r with
      | nil => exact ⟨0, Nat.zero_le _, h⟩
      | cons b rs =>
        cases op : rowFast table q b with
        | zero => simp [op] at h
        | succ code =>
          have row := (rowFast_eq table q b).symm.trans op
          cases dir : bit (code/2) with
          | true =>
            exact advance (y := ⟨code/4, bit code :: l, rs⟩)
              (by simp [Window.step, stepBy, row, dir])
              (by simpa only [runUntil, op, dir, ite_true] using h)
          | false =>
            cases l with
            | nil => simp [op, dir] at h
            | cons x xs =>
              exact advance (y := ⟨code/4, xs, x :: bit code :: rs⟩)
                (by simp [Window.step, stepBy, row, dir])
                (by simpa only [runUntil, op, dir, Bool.false_eq_true, ite_false] using h)

end Turing.Machine.Offset.Window
