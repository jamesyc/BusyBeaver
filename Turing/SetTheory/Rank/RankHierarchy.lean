module
public import Turing.SetTheory.Recursion.RecursionExistence
public import Turing.SetTheory.Membership.RankExistence

open Turing.Logic.Membership
@[expose] public section

namespace Turing.SquareRepresentation

open Turing.Calculus.RelationEquations

open Turing.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A}

namespace SquareContext

variable (N : SquareContext M V)

def AllPowers (graph stage : V) : Prop :=
  Turing.SetTheory.Membership.AllPowers N.mem graph stage

theorem allPowers_exists (graph : V) : ∃ stage, N.AllPowers graph stage :=
  Turing.SetTheory.Membership.allPowers_exists N.operations N.pureSchemas.replacement graph

theorem allPowers_unique {graph a b : V} (ha : N.AllPowers graph a) (hb : N.AllPowers graph b) :
    a = b := Turing.SetTheory.Membership.allPowers_unique N.operations.extensional ha hb

end SquareContext

namespace Definable

variable {N : SquareContext M V} {n i j : Nat}

theorem allPowers (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun s => N.AllPowers (s i) (s j)) := by
  have code := graphValue (N := N) (n := n + 3) (i := i + 3) (j := 1) (k := 0)
    (by omega) (by omega) (by omega)
  have sub := subset (N := N) (n := n + 3) (i := 2) (j := 0) (by omega) (by omega)
  exact all (iff (mem (i := 0) (j := j + 1) (by omega) (by omega)) (ex (ex (code.and sub))))

theorem successor (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun s => Turing.SetTheory.Arithmetic.Succ N.mem (s i) (s j)) :=
  all (iff (mem (i := 0) (j := j + 1) (by omega) (by omega))
    ((mem (i := 0) (j := i + 1) (by omega) (by omega)).or
      (eq (i := 0) (j := i + 1) (by omega) (by omega))))

end Definable

namespace SquareContext

variable (N : SquareContext M V)

theorem internal_succ (a b : V) : Turing.SetTheory.Arithmetic.Succ N.mem a b ↔ b = N.succ a :=
  ⟨fun h => N.operations.extensional b (N.succ a) fun x => (h x).trans (N.mem_succ a x).symm,
    fun h => h.symm ▸ N.mem_succ a⟩

structure Hierarchy (height graph : V) : Prop where
  functionOn : Turing.SetTheory.Arithmetic.FunctionOn N.mem graph (N.succ height)
  members : ∀ b stage, Turing.SetTheory.Arithmetic.At N.mem graph b stage →
    ∀ x, N.mem x stage ↔ ∃ a, N.mem a b ∧ ∃ earlier, Turing.SetTheory.Arithmetic.At N.mem graph a earlier ∧ Turing.SetTheory.Membership.Subset N.mem x earlier

def Rank (height stage : V) : Prop :=
  Turing.SetTheory.Membership.Ordinal N.mem height ∧ ∃ graph, N.Hierarchy height graph ∧ Turing.SetTheory.Arithmetic.At N.mem graph height stage

theorem Hierarchy.internal {height graph : V} (h : N.Hierarchy height graph) :
    Internal.Hierarchy N.mem graph (N.succ height) :=
  ⟨h.functionOn, fun b _ s entry => h.members b s entry⟩

theorem rank_exists {height : V} (ho : Turing.SetTheory.Membership.Ordinal N.mem height) : ∃ stage, N.Rank height stage := by
  have next := N.ordinal_succ ho
  obtain ⟨stage, _, domain, graph, succ, hierarchy, atHeight⟩ :=
    Turing.SetTheory.Membership.rank_exists_of_successor N.operations N.pureSchemas
      ⟨ho.transitive, ho.members_transitive⟩ (N.mem_succ height) (next.hasMinima)
  obtain rfl := (N.internal_succ height domain).mp succ
  exact ⟨stage, ho, graph, ⟨hierarchy.1, fun _ _ h =>
    hierarchy.2 _ (SetRecursion.at_domain hierarchy.1 h) _ h⟩, atHeight⟩

theorem hierarchy_unique {height f g : V} (ho : Turing.SetTheory.Membership.Ordinal N.mem height)
    (hf : N.Hierarchy height f) (hg : N.Hierarchy height g) : f = g := by
  have ord := N.ordinal_succ ho
  apply N.function_ext hf.functionOn hg.functionOn
  intro i v hi
  have agree {a b : V} (left : Turing.SetTheory.Arithmetic.At N.mem f i a) (right : Turing.SetTheory.Arithmetic.At N.mem g i b) : a = b :=
    Turing.SetTheory.Membership.hierarchy_agreement N.operations.extensional N.pureSchemas.separation
      ord.transitive (ord.hasMinima) (hf.internal N) (hg.internal N) hi left right
  constructor
  · intro hv
    obtain ⟨w, hw, _⟩ := hg.functionOn.1 i hi
    exact (agree hv hw).symm ▸ hw
  · intro hv
    obtain ⟨w, hw, _⟩ := hf.functionOn.1 i hi
    exact (agree hw hv) ▸ hw

theorem rank_unique {height a b : V} (ha : N.Rank height a) (hb : N.Rank height b) : a = b := by
  obtain ⟨ordinal, f, hf, atF⟩ := ha
  obtain ⟨_, g, hg, atG⟩ := hb
  have ho := N.ordinal_succ ordinal
  exact Turing.SetTheory.Membership.hierarchy_agreement N.operations.extensional N.pureSchemas.separation
    ho.transitive (ho.hasMinima) (hf.internal N) (hg.internal N)
    ((N.mem_succ _ _).mpr (.inr rfl)) atF atG

end SquareContext
end Turing.SquareRepresentation
