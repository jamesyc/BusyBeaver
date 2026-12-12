module
import Turing.RegisterMachine.Tape.UnarySimulation

open Turing.RegisterMachine.DecoderFrame

example (layout : UnaryLayout) (pc : List Bool) (width r : Nat) (hr : r < layout.count)
    (values : Nat → Nat) (slack : Nat) (zero : values r = 0) :
    FrameReading.native.read
      (layout.frameAtLeast pc width (Turing.Store.set «variables» r [])) (layout.values values slack) =
    FrameReading.native.read (layout.frameAtLeast pc width «variables») (layout.values values slack) :=
  FrameReading.native.empty layout pc width r hr values slack zero
