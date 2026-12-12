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

open Turing.RegisterMachine.DecoderFrame (UnaryLayout)

export Turing.RegisterMachine.DecoderFrame (Registers «variables»)

/-- Machine-owned literal control labels. Reusable callers can use the checked
binary parser in `DecoderFrame` instead. -/
def controlBits (pc : String) : List Bool := pc.toList.map (· == '1')

@[simp] theorem controlBits_length (pc : String) : (controlBits pc).length = pc.length := by
  simp [controlBits, String.length_toList]

def layout : UnaryLayout := ⟨106,controlBits "01111110",9,false⟩

/-- The historical decoder uses minimum-width padding. -/
abbrev frame (pc : String) (width : Nat) (rs : Registers) :=
  layout.frameAtLeast (controlBits pc) width rs

abbrev frameNames (pc : List Char) (width : Nat) (rs : Registers) :=
  layout.frameAtLeast (pc.map (· == '1')) width rs

theorem frameNames_eq (pc n rs) : frameNames pc n rs = frame (String.ofList pc) n rs := by
  simp [frameNames, frame, controlBits]

def checkStop (src : WordConfig) : Bool :=
  match replay 500 src with
  | none => false
  | some out => out.q == 282

end Berkeley_279.Native
