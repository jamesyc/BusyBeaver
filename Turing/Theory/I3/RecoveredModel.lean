module
public import Turing.SetTheory.Rank.LimitEmbedding
public import Turing.Theory.I3.Model
@[expose] public section

namespace Turing.SquareRepresentation.NamedModel

open Turing.Equations

open Turing.Logic.FirstOrder SetContext

variable {A V : Type} {M : Algebra A} (N : NamedModel M V)

/-- The limit of the internally coded critical sequence carries the
nonidentity elementary embedding required by the literal I3 axiom. -/
theorem recovered_i3 : Internal.HasI3 N.mem := by
  obtain ⟨w,active,omega⟩ := N.active_omega_exists
  obtain ⟨point,stage,crit⟩ := N.critical_exists
  obtain ⟨heights,stages,run,h0,s0⟩ := N.critical_run omega active crit
  obtain ⟨limit,rank,below,covers⟩ := run.limitRank omega
  obtain ⟨graph,into,values⟩ := N.limit_graph run omega covers
  have pointIn := N.rank_contains_ordinal rank point.val (below N.empty point.val h0)
  have edge := (values point.val (N.embedding point).val).mpr ⟨pointIn,N.embedding_edge point⟩
  have otherIn := into.2 point.val pointIn (N.embedding point).val edge
  have different : point.val ≠ (N.embedding point).val := by
    intro eq
    have moved : N.mem point.val (N.embedding point).val := crit.movesUp
    exact crit.rank.1.not_mem_self N.toSetContext (by simpa only [← eq] using moved)
  exact ⟨w, N.union (N.range heights), limit, graph, omega, N.rank_to_internal rank, run.limit_inductive omega rank below, into,
    ⟨point.val, (N.embedding point).val, pointIn, otherIn, edge, different⟩,
    N.limit_embedding_elementary run omega active covers values⟩

theorem recovered_model : ZFCI3Model N.mem := by
  intro p h env
  rcases h with zf | choice | same
  · exact N.recovered_zfc p (Or.inl zf) env
  · exact N.recovered_zfc p (Or.inr choice) env
  · subst p
    exact SetFormula.holds_i3.mpr N.recovered_i3

end Turing.SquareRepresentation.NamedModel

namespace Turing.Equations

theorem consistency_of_equational_underivability
    (h : ¬Derives Manifest.final (.const .D) (.const .J)) : Turing.Logic.FirstOrder.ZFCI3Consistent := by
  obtain ⟨_, _, _, ⟨N⟩⟩ := Turing.SquareRepresentation.namedModel_of_underivability h
  exact Turing.Theory.I3.consistency_of_model N.mem N.exists_point N.recovered_model

end Turing.Equations
