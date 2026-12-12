module
public import Turing.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundCutoffs
public import Turing.Theory.I0.Iteration.Choice.ChoiceForcingReflectedLevels

public section


open Turing.SetTheory.Coding.FormulaWords Turing.OmegaInterpretation

open Turing.SetTheory.Graphs (function_value_entry)

open Turing.SetTheory.Rank (SuccClosed)

open Turing.SetTheory
open Turing.SetTheory.Classes (TransitiveClass)
open Turing.SetTheory.Graphs

namespace Turing.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open Turing.Theory.I0.Iteration Turing.SetTheory.RankStage Turing.SetTheory.RankStatement Turing.SetTheory.RelativeHierarchy Turing.SetTheory.Graphs
attribute [local instance] Turing.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A reflecting cardinal of the outer generic model reflects all
parameters and all heights in its transitive ZF rank. In particular,
the outer elementary graph is itself an element of that rank. -/
theorem capture_inside_rank (height : Ordinal V) (closed : SuccClosed height) (omegaIn : (ω : V) ∈ cumulativeLevel height.val)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (δ : Points height)
    (reflects : ReflectsRanks height.val δ.val) (cut t A : Points height) (low : cut ∈ δ)
    (ot : IsOrdinal t) (high : δ ∈ t) (inPool : A ∈ cumulativeLevel t) :
    CapturesRank cut δ t A := by
  let P (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (Turing.SetTheory.Rank.level_transitive height).transitive _ ha _ hb,
    by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  letI : TransitiveClass.ContainsOmega P := ⟨omegaIn⟩
  let τ := ((TransitiveClass.ordinal_iff (P := P) t).mp ot).toOrdinal
  have th : τ < height := (Turing.SetTheory.Rank.ordinal_mem_level_iff τ height).mp t.property
  have level (a : Ordinal V) (ah : a < height) :
      (cumulativeLevel (⟨a.val,Turing.SetTheory.Rank.ordinal_subset_level height _ ah⟩ : Points height)).val = cumulativeLevel a.val := by
    exact TransitiveClass.cumulativeLevel_val_through (P := P) a (Turing.SetTheory.Rank.level_in_level height ah)
      (fun β h => Turing.SetTheory.Rank.ordinal_subset_level height _ (lt_of_le_of_lt h ah)) a le_rfl
  have atT : (cumulativeLevel t).val = cumulativeLevel t.val := level τ th
  obtain ⟨b,μ,e,a,bo,mo,ck,mb,bd,fn,pres,moves,fix,ha,atA⟩ :=
    reflects cut.val low t.val th high A.val ((congrArg (fun D : V => A.val ∈ D) atT).mp inPool)
  have bh := height.ordinal.toIsTransitive.transitive t.val th b
    (τ.ordinal.toIsTransitive.transitive δ.val high b bd)
  have mh := height.ordinal.toIsTransitive.transitive b bh μ mb
  let B : Points height := ⟨b,Turing.SetTheory.Rank.ordinal_subset_level height _ bh⟩
  let K : Points height := ⟨μ,Turing.SetTheory.Rank.ordinal_subset_level height _ mh⟩
  have atB : (cumulativeLevel B).val = cumulativeLevel b := level bo.toOrdinal bh
  have atK : (cumulativeLevel K).val = cumulativeLevel μ := level mo.toOrdinal mh
  have eIn := subset_small height (Turing.SetTheory.Forcing.RankForcing.product_in_limit height closed
    (Turing.SetTheory.Rank.level_in_level height bh) (Turing.SetTheory.Rank.level_in_level height th)) (subset_prod_of_mem_function fn)
  let g : Points height := ⟨e,eIn⟩
  let name : Points height := ⟨a,cumulativeLevel_mono (show bo.toOrdinal ≤ height from le_of_lt bh) _ ha⟩
  have gf : g ∈ (cumulativeLevel t) ^ (cumulativeLevel B) := (class_function_iff (P := P) _ _ _).mpr
    (by simpa only [atB,atT] using fn)
  have val (x : Points height) (inside : x ∈ cumulativeLevel B) : (value g x).val = value e x.val := by
    letI := IsFunction.of_mem fn
    exact (value_of_entry ((class_entry_iff (P := P) _ _ _).mp (function_value_entry gf inside))).symm
  have memB {x : Points height} (hx : x.val ∈ cumulativeLevel b) : x ∈ cumulativeLevel B :=
    (congrArg (fun D : V => x.val ∈ D) atB).mpr hx
  refine ⟨B,K,g,name,(TransitiveClass.ordinal_iff (P := P) B).mpr bo,(TransitiveClass.ordinal_iff (P := P) K).mpr mo,
    ck,mb,bd,gf,class_preservesSatisfaction_of_ambient (P := P) (by simpa only [atB,atT] using pres),
    Subtype.ext ((val K (memB (Turing.SetTheory.Rank.ordinal_subset_level bo.toOrdinal _ mb))).trans moves),?_,memB ha,
    Subtype.ext ((val name (memB ha)).trans atA)⟩
  intro x hx
  have small : x.val ∈ cumulativeLevel μ := (congrArg (fun D : V => x.val ∈ D) atK).mp hx
  exact Subtype.ext ((val x (memB (cumulativeLevel_mono (show mo.toOrdinal ≤ bo.toOrdinal from le_of_lt mb) _ small))).trans (fix _ small))

end Turing.Theory.I0.Iteration.RankGround
