module
import Turing.Machine.Offset.WindowWalk

open Turing.Machine.Offset

private def entry : Window := ⟨0, [], [false]⟩
private def exit : Window := ⟨1, [false], []⟩

-- The walk stops at the right edge of the known tape.
example (left right : Nat) :
    ∃ n ≤ 1, run ⟨7⟩ n (entry.extend left right) = some (exit.extend left right) := by
  have walked : Window.runUntil ⟨7⟩ (fun _ => false) 1 entry = some exit := by decide
  obtain ⟨n, bound, ran⟩ := Window.runUntil_sound walked
  exact ⟨n, bound, Window.run_extend ran left right⟩

example : Window.runUntilDiagnostic ⟨7⟩ (fun _ => false) 1 entry = .rightEdge exit := rfl
example : Window.runUntilDiagnostic ⟨1⟩ (fun _ => false) 1 entry = .leftEdge entry := rfl
example : Window.runUntilDiagnostic ⟨0⟩ (fun _ => false) 1 entry = .halted entry := rfl
example : Window.runUntilDiagnostic ⟨7⟩ (fun _ => false) 0 entry = .fuelExhausted entry := rfl
