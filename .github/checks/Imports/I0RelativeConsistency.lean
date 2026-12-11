module
import Turing.Theory.I0.LimitForward

open FFL.Entailment

example : Consistent Turing.Theory.I0.zfcI0 →
    Consistent Turing.SetTheory.Rank.rankChoiceTheory :=
  Turing.Theory.I0.rankChoice_consistency_of_i0
