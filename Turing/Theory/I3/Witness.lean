module
public import Turing.SetTheory.Embeddings.SetGraph
public import Turing.Theory.I3.NamedModels

open Turing.Logic.Membership

@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder.Internal
open Turing.SetTheory.Arithmetic
open Turing.SetTheory.Embeddings

variable {V : Type u} {E : V → V → Prop}

structure Witness (E : V → V → Prop) (w height stage graph : V) : Prop where
  omega : Omega E w
  rank : RankLike E height stage
  limit : Inductive E height
  mapping : FunctionInto E graph stage stage
  moved : ∃ x y, E x stage ∧ E y stage ∧ At E graph x y ∧ x ≠ y
  elementary : InternallyElementaryOn E w stage graph

variable {w height stage graph : V}

theorem Witness.toHasI3 (j : Witness E w height stage graph) : HasI3 E :=
  ⟨w, height, stage, graph, j.omega, j.rank, j.limit, j.mapping, j.moved, j.elementary⟩

theorem Witness.setGraph (j : Witness E w height stage graph) :
    SetGraphEmbedding E w stage stage graph :=
  SetGraphEmbedding.of_self j.mapping j.elementary

theorem hasI3_iff_witness : HasI3 E ↔ ∃ w height stage graph, Witness E w height stage graph := by
  constructor
  · rintro ⟨w, height, stage, graph, omega, rank, limit, mapping, moved, elementary⟩
    exact ⟨w, height, stage, graph, ⟨omega, rank, limit, mapping, moved, elementary⟩⟩
  · rintro ⟨_, _, _, _, witness⟩
    exact witness.toHasI3

end Turing.Theory.I3
