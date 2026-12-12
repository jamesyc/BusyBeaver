module
import Turing.Theory.I0.Iteration.Consistency

open FFL.Entailment

example : Consistent Turing.Theory.I0.zfcI0 →
    Consistent Turing.SetTheory.Rank.rankChoiceTheory :=
  Turing.Theory.I0.Iteration.rank_choice_consistency_of_i0
