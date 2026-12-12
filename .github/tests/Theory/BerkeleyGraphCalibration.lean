module
import Turing.Theory.Berkeley.GraphEquivalence

open Turing.Logic.Membership

open Turing.SetTheory.Graph

-- Use the library's own graph sentence as a client of the emitted-sentence API.
example : Turing.Logic.Membership.Theory.Consistent (Turing.Logic.AxiomSet.adjoin Turing.Theory.ZF.Axiom graphSentence) ↔ Turing.Theory.Berkeley.zfBerkeley.Consistent :=
  Turing.Theory.Berkeley.extensionConsistent_iff_of_graph graphSentence_closed
    (fun mem _ _ => eval_graphSentence mem)
