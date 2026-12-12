module
public import Turing.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundElementary
public import Turing.Theory.I0.Iteration.Choice.ChoiceForcingReflectingCardinals

@[expose] public section


open Turing.SetTheory.Coding.FormulaWords Turing.OmegaInterpretation

open Turing.SetTheory Turing.SetTheory.Choice
open Turing.SetTheory.Classes (TransitiveClass)
namespace Turing.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory


open Turing.SetTheory.Rank (cumulativeLevel)

open Turing.Theory.I0.Iteration Turing.SetTheory.RelativeHierarchy Turing.FirstOrder.MembershipFragment
attribute [local instance] Turing.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In a rank which already satisfies ZF the ambient DC branch on X
belongs to the rank: it is a subset of the internal product ω × X. -/
theorem rank_dc (γ : Ordinal V) [Nonempty (Points γ)] [(Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (omegaIn : (ω : V) ∈ cumulativeLevel γ.val) (dc : Turing.SetTheory.Choice.PointedDC V) : Turing.SetTheory.Choice.PointedDC (Points γ) := by
  let P (x : V) := x ∈ cumulativeLevel γ.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (Turing.SetTheory.Rank.level_transitive γ).transitive _ ha _ hb,
    by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γ))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  have ωEq := TransitiveClass.omega_val (P := P) omegaIn
  intro r X a bounds start serial
  have bounded : r.val ⊆ X.val ×ˢ X.val := by
    intro z hz
    let t : Points γ := ⟨z,(Turing.SetTheory.Rank.level_transitive γ).transitive _ r.property _ hz⟩
    exact class_product_val (P := P) X X ▸ (show t.val ∈ (X ×ˢ X).val from bounds t hz)
  have total (x : V) (hx : x ∈ X.val) : ∃ y ∈ X.val, (⟨x,y⟩ₖ : V) ∈ r.val := by
    let t : Points γ := ⟨x,(Turing.SetTheory.Rank.level_transitive γ).transitive _ X.property _ hx⟩
    obtain ⟨y,hy,hit⟩ := serial t hx
    exact ⟨y.val,hy,(class_entry_iff (P := P) r t y).mp hit⟩
  obtain ⟨c,fn,starts,steps⟩ := dc r.val X.val a.val bounded start total
  let product := (ω : Points γ) ×ˢ X
  have prodEq : product.val = (ω : V) ×ˢ X.val := (class_product_val (P := P) _ _).trans (congrArg (fun t : V => t ×ˢ X.val) ωEq)
  have inRank := subset_small γ product.property (prodEq.symm ▸ subset_prod_of_mem_function fn)
  let path : Points γ := ⟨c,inRank⟩
  refine ⟨path,(class_function_iff (P := P) path (ω : Points γ) X).mpr ((congrArg (fun t : V => c ∈ X.val ^ t) ωEq).mpr fn),
    (class_entry_iff (P := P) path 0 a).mpr ?_,fun n hn x y u v => (class_entry_iff (P := P) r x y).mpr ?_⟩
  · simpa only [zero_def,TransitiveClass.empty_val (P := P)] using starts
  · apply steps n.val (ωEq ▸ (show n.val ∈ (ω : Points γ).val from hn)) x.val y.val ((class_entry_iff (P := P) path n x).mp u)
    simpa only [TransitiveClass.succ_val (P := P)] using (class_entry_iff (P := P) path (succ n) y).mp v

end Turing.Theory.I0.Iteration.RankGround
