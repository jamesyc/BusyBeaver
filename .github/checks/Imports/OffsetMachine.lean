module
import Turing.Machine.Offset.Window

open Turing.Machine.Offset

-- Digit 7 writes zero, moves right and enters state 1.
private def entry : Window := ⟨0, [], [false]⟩
private def exit : Window := ⟨1, [false], []⟩

example : entry.stepFast 7 = some exit := by decide

example (left right : Nat) :
    run 7 1 (entry.extend left right) = some (exit.extend left right) :=
  Window.run_extend (by decide) left right
