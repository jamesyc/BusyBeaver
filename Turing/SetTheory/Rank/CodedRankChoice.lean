module
public import Turing.SetTheory.Rank.FoundationEmbedding
public import Turing.SetTheory.Choice.CodedDependentChoice

@[expose] public section
namespace Turing.Theory.I0.Iteration.RankChoiceTheory
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory


/-- The ordinary ZF presentation of the two emitted assertions. -/
def theory : SetTheory := (𝗭𝗙 : SetTheory) ∪ ({InternalChoice.pointedSentence} ∪ {Turing.SetTheory.Rank.rankEmbeddingSentence})

end Turing.Theory.I0.Iteration.RankChoiceTheory
