module
public import I0469.I0NoNewDiagonalSubsets
public import I0469.ConsistencyProofTransportForward

public section
namespace PalomarI0469
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open RelativeHierarchy I0Witness

theorem no_new_diagonal_subsets (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    ForwardConsistency.NoNewDiagonalSubsets V := by
  intro height κ W X U graph history square Y k w closed choice pairs onto start each carrier transitive ident
  letI := class_zf Y
  let D := ℘ (carrierPoint Y)
  intro fn edges a sub constructed
  exact (ident a).mp (w.no_new_diagonal_subsets closed (w.carrier_clock_of_choice choice pairs onto) pairs onto start each carrier
    ((ident Y).mpr (base_in_class Y)) ((ident D.val).mpr D.property) fn
    (fun x hx y => (I0451.Logic.SetAssignments.at_iff_mem_kpair k x y).symm.trans (edges x hx y)) sub constructed)

theorem rank_choice_consistency_of_i0 : Consistent I0Theory.zfcI0 → Consistent RankChoiceTheory.theory :=
  ForwardConsistency.relative no_new_diagonal_subsets

/-- The literal 469-state machine does not halt on blank tape under the
ordinary consistency assumption of the archive. -/
theorem nonhalting_of_i0_consistency (h : Consistent I0Theory.zfcI0) : ¬ BinaryTape.Halts machine blank :=
  NativeInternalLogic.literal_nonhalting_iff_searched_consistent.mpr
    (NativeFoundation.searched_consistent_iff_rank_choice.mpr (rank_choice_consistency_of_i0 h))

end PalomarI0469
