module
public import I3_276.Machine.UnaryScans
public import Turing.Machine.Tape.SymbolicRun
@[expose] public section

namespace I3_276.VM

open I3_276.Shared
open Turing.Machine.Tape

export Turing.Machine.Tape (Atom WordConfig pack takeOne takeOne_sound)

abbrev Realizes := Turing.Machine.Tape.Realizes machine
abbrev moveBit := Turing.Machine.Tape.moveBit machine
abbrev moveBit_sound := @Turing.Machine.Tape.moveBit_sound _ machine
abbrev symStep := Turing.Machine.Tape.symStep machine straightRows [76]

@[simp] theorem symStep_bit {q dir rear b rest} (bound : q < machine.workingStates) :
    symStep ⟨q, dir, rear, .bit b :: rest⟩ = some (moveBit q dir rear b rest) := by
  simp [symStep, Turing.Machine.Tape.symStep, bound]

theorem symStep_sound {c t : WordConfig} (ok : symStep c = some t) : Realizes c t :=
  Turing.Machine.Tape.symStep_sound (carryTicks := fun _ => 5) straight_slide
    (fun listed => by
      obtain rfl := List.mem_singleton.mp listed
      exact carry_slide) ok

abbrev symStepCost := Turing.Machine.Tape.symStepCost straightRows [76] (fun _ => 5)

theorem symStep_run_cost {c t : WordConfig} (ok : symStep c = some t) (v : Nat → Nat) :
    Turing.PartialRun.advance (Turing.Machine.Packed.step machine) (c.decode v) (symStepCost v c) = some (t.decode v) :=
  Turing.Machine.Tape.symStep_run_cost (carryTicks := fun _ => 5) straight_slide
    (fun listed => by
      obtain rfl := List.mem_singleton.mp listed
      exact carry_slide) ok v

end I3_276.VM
