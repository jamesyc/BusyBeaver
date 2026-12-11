module
import Turing.RegisterMachine.Tape.DecoderFrame

open Turing.RegisterMachine.DecoderFrame

private def forward : Layout := ⟨3, "01", 2, false⟩
private def backward : Layout := { forward with descending := true }

example : forward.registers = [0, 1] := rfl
example : backward.registers = [1, 0] := rfl
example (rs : Nat → Nat) : forward.values rs 7 2 = 7 := rfl
example (rs : Nat → Nat) : backward.values rs 7 0 = rs 0 := rfl
