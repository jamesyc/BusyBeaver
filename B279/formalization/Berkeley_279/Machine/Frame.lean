/- Adapted from I3-276 at Turing commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.SymbolicReplay
public import Turing.RegisterMachine.Tape.DecoderFrame
@[expose] public section

open Turing

namespace Berkeley_279.Native
open Turing.Machine.Packed

abbrev Instruction := Turing.RegisterMachine.Instruction Nat String

open Turing.RegisterMachine.DecoderFrame (Layout)

export Turing.RegisterMachine.DecoderFrame (Registers «variables» assign bitsOf)

def layout : Layout := ⟨106,"01111110",9,false⟩

abbrev frame := layout.frame

abbrev frameNames := layout.frameNames

theorem frameNames_eq (pc n rs) : frameNames pc n rs = frame (String.ofList pc) n rs :=
  layout.frameNames_eq pc n rs

def checkStop (src : WordConfig) : Bool :=
  match replay 500 src with
  | none => false
  | some out => out.q == 282

end Berkeley_279.Native
