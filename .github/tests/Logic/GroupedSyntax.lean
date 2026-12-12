module
import Turing.Logic.GroupedBinaryStep.Syntax
import Turing.Logic.BinaryHaltingFormula.Syntax

open Turing.Machine.Binary Turing.Logic.Membership

example {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) (start : Q) : Sentence :=
  binaryHaltingSentenceWith (HistoryEdge.grouped labels table) labels table start
