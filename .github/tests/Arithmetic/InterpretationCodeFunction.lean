module
import Turing.Arithmetic.Interpretation.CodeFunction
import Turing.Arithmetic.Interpretation.Marker


set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.Independence.Theory.Definitions
  Turing.Calculus.SevenHead.Internal.Tait.Instance Turing.Calculus.CGB2.Certificates.Theory

open FFL FFL.FirstOrder Turing.Arithmetic.Interpretation
noncomputable example {L : Language} [L.Encodable] [L.LORDefinable] (ι : Interp L) :
    Turing.Arithmetic.CodeFunction := codeFunction ι

example {L : Language} (ι : Interp L) : Sentence L := markerSentence ι
