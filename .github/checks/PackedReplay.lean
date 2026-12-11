module
import Turing.Verification.PackedReplay

open Turing.Machine.Packed

/-- The false row loops; the true row moves right into terminal state 512. -/
def replayMachine : Machine ⟨10⟩ := Machine.ofLiteral ⟨10⟩ 1 (2049 * 4096 + 1)

def checkpoint : Configuration := ⟨0, 0, 2⟩
def terminal : Configuration := ⟨512, 0, 0⟩

example : run replayMachine 0 checkpoint = some checkpoint := by
  replay_segment 1

example : run replayMachine 2 checkpoint = some terminal := by
  replay_segment 1

example : run replayMachine 2 checkpoint = some terminal := by
  replay_segment 8

/-- error: expected a positive chunk bound -/
#guard_msgs in
example : run replayMachine 0 checkpoint = some checkpoint := by
  replay_segment 0

/--
error: replay endpoint was { state := 512, left := 0, right := 0 }, which does not match the goal
-/
#guard_msgs in
example : run replayMachine 2 checkpoint = some checkpoint := by
  replay_segment 1

/-- error: machine halted before completing the chunk at offset 2 -/
#guard_msgs in
example : run replayMachine 3 checkpoint = some terminal := by
  replay_segment 1

-- An uneven final segment must use the same checked endpoints and step count.
example : run (Machine.ofLiteral ⟨2⟩ 1 0) 13 blank = some blank := by
  replay_segment 3 balanced

example : run replayMachine 0 checkpoint = some checkpoint := by
  replay_segment 1 balanced
