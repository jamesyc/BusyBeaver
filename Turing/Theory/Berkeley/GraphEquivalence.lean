module
public import Turing.Logic.Membership.ExtensionModels
public import Turing.Theory.ZF.SchemaScope
public import Turing.Theory.ZF.Deduction
public import Turing.Theory.Berkeley.ZF
public import Turing.Theory.ZF.FoundationModels
public import Turing.Theory.Berkeley.CriticalBound
public import Turing.Theory.Berkeley.GraphFromEmbedding
public import Turing.SetTheory.Graphs.RelationalMovement
public import Turing.SetTheory.Graphs.TruthMapExtraction

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Theory.Berkeley

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.FirstOrder Turing.SetTheory Turing.SetTheory.Graph
open Turing.SetTheory.Graph (GraphSentenceMeaning)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

theorem restrictable_movement_of_graphSentence (graph : GraphSentenceMeaning memRel) :
    HasRestrictableMovingSet (ω : V) := by
  obtain ⟨a,movement⟩ := Turing.SetTheory.Graph.graphSentence_has_relational_movement graph
  refine ⟨a,fun D transD aD => ?_⟩
  let N := truthAmbient (ω : V) D
  have transN := truthAmbient_transitive (ω : V) D
  have dN := (truthAmbient_parameters (ω : V) D).2.1
  have sub : a ⊆ N := fun x xa => transN.transitive D dN x (transD.transitive a aD x xa)
  obtain ⟨j,map,z,za,moved⟩ :=
    movement N transN sub 6 (truthPredicate (ω : V) D) (truthPredicate_definable _ _)
  have h := map.toTruthMap ((Arithmetic.omega_iff (ω : V)).mpr rfl)
  obtain ⟨r,embedding,read⟩ := h.restrictable transD
  exact ⟨r,embedding,z,za,fun fixed => moved ((read z z).mp fixed).2⟩

theorem graphSentence_iff_berkeleyAxiom (env : Nat → V) :
    GraphSentenceMeaning memRel ↔ eval memRel berkeleyAxiom env :=
  ⟨fun graph => berkeleyAxiom_of_restrictable_movement (restrictable_movement_of_graphSentence graph) env,
    graphSentence_of_berkeley⟩

/-- Calibrate a closed membership sentence whose interpretation is the self-coded
graph condition. Its emitted syntax may differ between proof enumerators. -/
theorem extensionConsistent_iff_of_graph {p : Formula} (closed : Closed p)
    (reads : ∀ {U : Type} (mem : U → U → Prop), Nonempty U → Turing.Theory.ZF.Model mem →
      ∀ s : Nat → U,
      eval mem p s ↔ GraphSentenceMeaning mem) :
    Turing.Logic.Membership.Theory.Consistent (Turing.Logic.AxiomSet.adjoin Turing.Theory.ZF.Axiom p) ↔ zfBerkeley.Consistent := by
  apply Turing.Logic.Membership.Theory.consistent_adjoin_iff_of_eval_iff Turing.Theory.ZF.Axiom
    (fun _ => Turing.Theory.ZF.Axiom.closed) Turing.Theory.ZF.equalityDerivations closed berkeleyAxiom_closed
  intro U mem inhabited zf s
  letI : Nonempty U := inhabited
  letI : SetStructure U := ⟨fun y x => mem x y⟩
  letI : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := Turing.Theory.ZF.models_foundationZF_of_satisfiesZF zf
  exact (reads mem inhabited zf s).trans (graphSentence_iff_berkeleyAxiom s)

end Turing.Theory.Berkeley
