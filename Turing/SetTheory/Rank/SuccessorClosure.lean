module
public import Turing.SetTheory.Rank.OrdinalCases
public import Turing.SetTheory.Coding.FiniteFormulaEncoding
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Turing.SetTheory.Coding.AssignmentCode
public import Turing.FirstOrder.MembershipFragment
public import Turing.Store
public import Turing.FirstOrder.MembershipElementarity
public import Turing.SetTheory.Rank.CodedElementarity
public import Turing.SetTheory.Rank.CodedNaturals

@[expose] public section

open Turing.OmegaInterpretation

open Turing.SetTheory
namespace Turing.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.SetAssignments


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)


private def largestFormula : Turing.FirstOrder.MembershipFragment.Formula 1 :=
  .universal (.universal (.imp (.mem 0 1) (.mem 0 2)))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_largest {D : V} (trans : IsTransitive D) (p : Domain E D) :
    largestFormula.eval (fun (x y : Domain E D) => E x.val y.val) ![p] ↔
      ∀ x ∈ D, x ⊆ p.val := by
  simp only [largestFormula, Turing.FirstOrder.MembershipFragment.Formula.eval_universal, Turing.FirstOrder.MembershipFragment.Formula.eval]
  change (∀ x y : Domain E D, y.val ∈ x.val → y.val ∈ p.val) ↔ _
  constructor
  · intro h x hx y hy
    exact h ⟨x, hx⟩ ⟨y, trans.transitive x hx y hy⟩ hy
  · intro h x y hy
    exact h x.val x.property y.val hy

theorem largest_fixed {D : V} (trans : IsTransitive D) {f : Domain E D → Domain E D}
    (elementary : Turing.FirstOrder.MembershipFragment.Elementary (fun x y => E x.val y.val) f) (p : Domain E D)
    (largest : ∀ x ∈ D, x ⊆ p.val) : f p = p := by
  have old := (eval_largest trans p).mpr largest
  have vals : f ∘ (![p] : Fin 1 → Domain E D) = ![f p] := by
    funext i
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have preserved := (elementary largestFormula ![p]).mp old
  rw [vals] at preserved
  have new := (eval_largest trans (f p)).mp preserved
  exact Subtype.ext (subset_antisymm (largest _ (f p).property) (new _ p.property))

end Turing.SetTheory.RankStatement
