module
public import Turing.SetTheory.Coding.CarrierSatisfaction
public import Turing.Theory.I0.Witness
public import Turing.SetTheory.Coding.CodedElementarity
public import Turing.SetTheory.Rank.FoundationCollection
public import Turing.SetTheory.Coding.FoundationOperations
public import Turing.SetTheory.Classes.RelativeConstructibleSemantics
public import Turing.SetTheory.Rank.CodedLevels

@[expose] public section

open Turing.SetTheory.Classes (RelativeConstructible relativeConstructibleStage relativeConstructibleStage_defines relativeConstructible_defines)

open Turing.OmegaInterpretation

open Turing.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines)

open Turing.SetTheory.Classes Turing.SetTheory.Rank

open Turing.SetTheory
namespace Turing.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Theory.I0
open Turing.SetTheory.Rank (evenOrdinalDef)
open Turing.SetTheory.Classes (constructibleUltrafilterDef)
open Turing.SetTheory.Coding.SetElementarity (domainMem)
open Turing.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines)
open Turing.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair PreservesSatisfaction preservesSatisfaction_defines)
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.FormulaWords


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

export Turing.Theory.I0 (MapAt map_at_definable)

def Restricts (X U domain target graph : V) : Prop :=
  graph ∈ target ^ domain ∧ ∀ x ∈ domain, ∀ y, Turing.SetTheory.Coding.AssignmentCode.At E graph x y ↔ MapAt X U x y

theorem restriction_eval (X U domain target graph : V) :
    ultrapowerRestrictionDef.Evalb ![X, U, domain, target, graph] ↔ Restricts X U domain target graph := by
  simpa only [Restricts, I0.Restricts, at_iff_mem_kpair] using
    I0.restriction_eval X U domain target graph

theorem restricts_iff {X U d e g : V} : Restricts X U d e g ↔ I0.Restricts X U d e g := by
  simp only [Restricts, I0.Restricts, at_iff_mem_kpair]

theorem Restricts.map_iff {X U domain target graph x y : V} (h : Restricts X U domain target graph)
    (inside : x ∈ domain) : MapAt X U x y ↔ ⟨x, y⟩ₖ ∈ graph :=
  (h.2 x inside y).symm.trans (at_iff_mem_kpair graph x y)

theorem Restricts.map_unique {X U domain target graph x : V} (h : Restricts X U domain target graph)
    (inside : x ∈ domain) : ∃! y, MapAt X U x y := by
  simpa only [h.map_iff inside] using exists_unique_of_mem_function h.1 x inside

theorem Restricts.subset_of_domain {X U d e a b g h : V}
    (first : Restricts X U d a g) (second : Restricts X U e b h) (included : d ⊆ e) : g ⊆ h := by
  intro edge inside
  obtain ⟨x, hx, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function first.1 edge inside)
  exact (second.map_iff (included x hx)).mp ((first.map_iff hx).mpr inside)

/-- Each internal constructible stage has a set-sized graph of the same
ultrapower map. Satisfaction includes internally finite formula words. -/
theorem stage_graphs (X U : V) : elementaryOnConstructibleStagesDef.Evalb ![X, U] ↔
    ∀ a, IsOrdinal a → ∃ b g : V, IsOrdinal b ∧ MapAt X U a b ∧
      MapAt X U (relativeConstructibleStage X a) (relativeConstructibleStage X b) ∧
      Restricts X U (relativeConstructibleStage X a) (relativeConstructibleStage X b) g ∧
      PreservesSatisfaction (relativeConstructibleStage X a) (relativeConstructibleStage X b) g := by
  simpa [preservesSatisfaction_defines.iff, restricts_iff] using I0.stage_graphs X U

/-- Iteration keeps the same ultrapower witness. Only its graph reading changes. -/
abbrev Witness (height κ lower X U graph : V) := I0.Witness height κ lower X U graph

theorem Witness.codedRestriction {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    Restricts X U lower lower graph := restricts_iff.mpr w.restriction

export Turing.Theory.I0 (models_iff_witness)

/-- A stage restriction agrees with the ultrapower map and preserves
ordinary formulas between its two possibly different stage domains. -/
theorem Restricts.elementary {X U d e g : V} (restriction : Restricts X U d e g)
    (preserves : PreservesSatisfaction d e g) :
    ∃ f : Domain E d → Domain E e, (∀ x, MapAt X U x.val (f x).val) ∧
      ∀ {n : Nat} (φ : Turing.FirstOrder.MembershipFragment.Formula n) (v : Fin n → Domain E d),
        φ.eval (domainMem d) v ↔ φ.eval (domainMem e) (f ∘ v) := by
  have output (x : Domain E d) := exists_of_mem_function restriction.1 x.val x.property
  let f (x : Domain E d) : Domain E e := ⟨Classical.choose (output x), (Classical.choose_spec (output x)).1⟩
  have entries (x : Domain E d) : At E g x.val (f x).val :=
    (at_iff_mem_kpair g _ _).mpr (Classical.choose_spec (output x)).2
  exact ⟨f, fun x => (restriction.2 x.val x.property _).mp (entries x),
    fun φ v => formula_eval_of_coded_map preserves φ v (f ∘ v) (fun i => entries (v i))⟩

end Turing.Theory.I0.Iteration
