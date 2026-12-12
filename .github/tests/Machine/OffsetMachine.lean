module
import Turing.Machine.Offset.Window

open Turing.Machine.Offset

-- Digit 7 writes zero, moves right and enters state 1.
private def entry : Window := ⟨0, [], [false]⟩
private def exit : Window := ⟨1, [false], []⟩

example : entry.stepFast ⟨7⟩ = some exit := by decide

example (left right : Nat) :
    Turing.PartialRun.advance (Turing.Machine.Offset.step ⟨7⟩) (entry.extend left right) 1 = some (exit.extend left right) :=
  Window.run_extend (by decide) left right

example : transition true true 511 = none := by decide
example : (transition false true 511).map Fin.val = some 2047 := by decide
example : (transition true false 511).map Fin.val = some 2046 := by decide
example : transition false false 512 = none := by decide
example : transitionCode true false 17 = 70 := by decide
example : digit ⟨2048⟩ 0 = 0 ∧ digit ⟨2048⟩ 1 = 1 := by decide
example : digit (Table.ofRows [⟨2047, by decide⟩, ⟨7, by decide⟩]) 1 = 7 := by decide
example : True := by
  fail_if_success have accidentallyUntagged : Table := (7 : Nat)
  trivial
