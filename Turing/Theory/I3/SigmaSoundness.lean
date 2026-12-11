module
public import Turing.Theory.I3.ArithmeticSoundness

@[expose] public section

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder

theorem ArithmeticSigma1Sound.consistent (h : ArithmeticSigma1Sound) : ZFCI3Consistent :=
  sigmaReading.consistent_of_soundness ZFCI3Axiom h

end Turing.Theory.I3
