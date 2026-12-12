module
public import Turing.SetTheory.Classes.Coded.Extension
public import Turing.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import Turing.Theory.I0.Iteration.Rank.PowerRestriction
public import Turing.SetTheory.Rank.CodedEmbedding
public import Turing.SetTheory.Classes.TransitiveClassStages
public import Turing.SetTheory.Classes.FiniteConstructibleSubsets
public import Turing.SetTheory.Coding.AssignmentCode
public import Turing.SetTheory.Coding.CodedElementarity
public import Turing.SetTheory.Classes.Coded.Sequences
public import Turing.SetTheory.Classes.Coded.TupleSemantics
public import Turing.SetTheory.Rank.CodedLevels
public import Turing.SetTheory.Classes.TransitiveClass
public import Turing.SetTheory.Rank.FoundationSemantics
public import Mathlib.Order.Defs.PartialOrder

public section


open Turing.SetTheory.Recursion

open Turing.SetTheory.Coding.FormulaWords Turing.OmegaInterpretation Turing.SetTheory.Recursion

open Turing.SetTheory
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open Turing.SetTheory.Rank (cumulativeLevel)
open Turing.SetTheory.Coding.AssignmentCode (At)
open Turing.SetTheory.Coding.SetAssignments (CodedElementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- At a successor height the carrier itself has double-successor
rank. Only a successor-closed height requires passing to an extension. -/
theorem rank_or_limit_height {height κ lower X U graph : V} (w : Turing.Theory.I0.Iteration.Witness height κ lower X U graph) :
    (V↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) ∨
      Turing.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal := by
  rcases Turing.SetTheory.Rank.succ_or_closed w.heightOrdinal.toOrdinal with ⟨β, shape⟩ | closed
  · obtain ⟨j, coded, inside, moves⟩ := w.restricts_carrier
    have exactRank : X = cumulativeLevel (β.succ.succ : V) :=
      w.carrier.trans (congrArg (fun a : V => cumulativeLevel (SetTheory.succ a)) (congrArg Ordinal.val shape))
    refine .inl (RankStatement.models_iff_embedding.mpr ⟨β, j, ?_⟩)
    rw [← exactRank]
    exact ⟨coded, κ, inside, moves⟩
  · exact .inr closed

end Turing.SetTheory.RelativeHierarchy
