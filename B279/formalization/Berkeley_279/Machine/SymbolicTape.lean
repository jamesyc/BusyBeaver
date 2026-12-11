/- Adapted from I3-276 at Turing commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.UnaryScans
public import Turing.Machine.Tape.SymbolicRun
@[expose] public section

namespace Berkeley_279.Native

open Berkeley_279.Machine
open Turing.Machine.Tape

export Turing.Machine.Tape (Atom WordConfig pack takeOne takeOne_sound)

abbrev Realizes := Turing.Machine.Tape.Realizes mirrorMachine
abbrev moveBit := Turing.Machine.Tape.moveBit mirrorMachine
abbrev moveBit_sound := @Turing.Machine.Tape.moveBit_sound _ mirrorMachine
abbrev symStep := Turing.Machine.Tape.symStep mirrorMachine straightRows [5]

@[simp] theorem symStep_bit {q dir rear b rest} (bound : q < mirrorMachine.workingStates) :
    symStep ⟨q, dir, rear, .bit b :: rest⟩ = some (moveBit q dir rear b rest) := by
  simp [symStep, Turing.Machine.Tape.symStep, bound]

theorem symStep_sound {c t : WordConfig} (ok : symStep c = some t) : Realizes c t :=
  Turing.Machine.Tape.symStep_sound (carryTicks := fun _ => 5) straight_slide
    (fun listed => by
      obtain rfl := List.mem_singleton.mp listed
      exact carry_slide) ok

end Berkeley_279.Native
