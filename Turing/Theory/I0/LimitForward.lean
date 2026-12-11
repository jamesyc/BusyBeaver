module
public import Turing.Theory.I0.ZFC
public import Turing.SetTheory.Rank.FoundationRankChoice
public import Turing.Theory.I0.Iteration.Consistency

@[expose] public section

open Turing.SetTheory Turing.SetTheory.Choice

namespace Turing.Theory.I0

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Theory.I0.Iteration

/-- The first limit construction gives the relative consistency of the rank
self-embedding theory with pointed dependent choice. -/
theorem rankChoice_consistency_of_i0 :
    Consistent zfcI0 → Consistent Turing.SetTheory.Rank.rankChoiceTheory :=
  Iteration.rank_choice_consistency_of_i0

end Turing.Theory.I0
