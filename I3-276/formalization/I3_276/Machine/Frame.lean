module
public import I3_276.Machine.SymbolicReplay
public import Turing.RegisterMachine.Tape.DecoderFrame
@[expose] public section

open Turing

namespace I3_276.VM
open Turing.Machine.Packed

abbrev Instruction := Turing.RegisterMachine.Instruction Nat String

open Turing.RegisterMachine.DecoderFrame (Layout)

export Turing.RegisterMachine.DecoderFrame (Registers «variables» assign bitsOf)

def layout : Layout := ⟨78,"101111100",11,true⟩

abbrev frame := layout.frame

abbrev frameNames := layout.frameNames

theorem frameNames_eq (pc n rs) : frameNames pc n rs = frame (String.ofList pc) n rs :=
  layout.frameNames_eq pc n rs

def checkStop (src : WordConfig) : Bool :=
  match replay 500 src with
  | none => false
  | some out => out.q == 276

end I3_276.VM
