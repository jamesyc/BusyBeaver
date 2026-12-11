module
import Turing.Theory.I3.ChoiceSetup

open Turing.Logic.Membership

open Turing.Logic.FirstOrder
open Turing.Theory.I3

example {V : Type} {E : V → V → Prop} (listed : Turing.Logic.FirstOrder.Expanded.Listing V) (model : ZFCI3Model E) :
    ∃ G, Nonempty (ChoiceSetup E G) :=
  choiceSetup_of_countable_model listed model
