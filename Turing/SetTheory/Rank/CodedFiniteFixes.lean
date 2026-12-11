module
public import Turing.SetTheory.Rank.CodedLevels
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Z.Z
public import Turing.SetTheory.Coding.AssignmentCode
public import Turing.SetTheory.Coding.SetAssignments
public import Turing.SetTheory.Coding.ZFModel
public import Turing.SetTheory.Rank.CodedFiniteTraces
public import Turing.SetTheory.Rank.CodedFiniteTraceFormulas
public import Turing.SetTheory.Rank.CodedWitness
public import Init.Classical
public import Init.Prelude
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Basic

@[expose] public section

open Turing.SetTheory
namespace Turing.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode
open Turing.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

private theorem sparePoint {D : V} (points : Fin 4 ↪ Point D) (a b c : Point D) :
    ∃ spare : Point D, spare ≠ a ∧ spare ≠ b ∧ spare ≠ c := by
  classical
  by_contra none
  have incl : Finset.univ.image points ⊆ ({a, b, c} : Finset (Point D)) := by
    intro p hp
    by_contra absent
    exact none ⟨p, fun h => absent (by simp [h]), fun h => absent (by simp [h]), fun h => absent (by simp [h])⟩
  have bound := (Finset.card_le_card incl).trans Finset.card_le_three
  rw [Finset.card_image_of_injective _ points.injective] at bound
  simpa using bound

private structure Fragment {D : V} (f : Map D) : Prop where
  member (x y : Point D) : x.val ∈ y.val ↔ (f x).val ∈ (f y).val
  subset (x y : Point D) : x.val ⊆ y.val → (f x).val ⊆ (f y).val
  empty (x : Point D) : x.val = ∅ → (f x).val = ∅
  power (x y : Point D) : y.val = ℘ x.val → (f y).val = ℘ (f x).val

private theorem fragment_of_truth {D j U C : V} (w : Witness D j U C) (transitive : IsTransitive D)
    (closed : ∀ {x z : V}, x ∈ D → z ⊆ x → z ∈ D)
    (points : Fin 4 ↪ Point D) {f : Map D} (code : Encodes E D j f) : Fragment f := by
  classical
  have spare (x y : Point D) := sparePoint points x y y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have atom := Trace.atom (C := C) w.truth x y
    obtain ⟨s, sx, sy, _⟩ := spare x y
    have invariant := Trace.independent_relation E sx.symm sy.symm
    exact ⟨fun h => atom.transfer w.identity code h,
      fun h => Classical.byContradiction fun no =>
        (Trace.neg (C := C) w.truth s atom invariant).transfer w.identity code no h⟩
  · intro x y sub
    obtain ⟨i, ix, iy, _⟩ := spare x y
    obtain ⟨s, sx, sy, si⟩ := sparePoint points x y i
    exact (Trace.subset w.truth transitive x y i s ix.symm iy.symm si.symm sx.symm sy.symm).transfer w.identity code sub
  · intro x shape
    obtain ⟨i, ix, _, _⟩ := spare x x
    obtain ⟨s, sx, si, _⟩ := spare x i
    have emptyInside := (Trace.empty w.truth x i s ix.symm si.symm sx.symm).transfer w.identity code
      (fun z => shape.symm ▸ (not_mem_empty (x := z.val)))
    apply mem_ext_iff.mpr
    intro z
    exact ⟨fun present => (emptyInside ⟨z, transitive.transitive _ (f x).property z present⟩ present).elim,
      fun present => (not_mem_empty present).elim⟩
  · intro x y shape
    have different : x ≠ y := by
      intro same
      subst y
      have contained : x.val ∈ ℘ x.val := mem_power_iff.mpr (subset_refl x.val)
      rw [← shape] at contained
      exact mem_irrefl x.val contained
    obtain ⟨i, ix, iy, _⟩ := spare x y
    obtain ⟨s, sx, sy, si⟩ := sparePoint points x y i
    have powers := (Trace.relative_power w.truth transitive x y i s different ix.symm iy.symm si.symm sx.symm sy.symm)
      |>.transfer w.identity code (fun z => shape.symm ▸ mem_power_iff)
    apply mem_ext_iff.mpr
    intro z
    rw [mem_power_iff]
    constructor
    · intro hz
      exact (powers ⟨z, transitive.transitive _ (f y).property z hz⟩).mp hz
    · intro hz
      exact (powers ⟨z, closed (f x).property hz⟩).mpr hz

private def FixedBelow (j α n : V) : Prop :=
  n ⊆ α → (∀ x ∈ cumulativeLevel n, At E j x x) ∧
    (n ∈ α → At E j (cumulativeLevel n) (cumulativeLevel n))

private theorem fixedBelow_definable (j α : V) : ℒₛₑₜ-predicate[V] (FixedBelow j α) := by
  unfold FixedBelow
  have edge := Turing.SetTheory.Coding.SetAssignments.At_definable (V := V)
  have level := cumulativeLevel_defined (V := V)
  definability

theorem level_zero : cumulativeLevel (0 : V) = ∅ := by
  apply mem_ext_iff.mpr
  intro x
  change x ∈ cumulativeLevel ((⊥ : Ordinal V) : V) ↔ x ∈ (∅ : V)
  rw [mem_cumulativeLevel]
  simp

theorem level_in_level (α : Ordinal V) {β : V} (below : β ∈ (α : V)) :
    cumulativeLevel β ∈ cumulativeLevel (α : V) :=
  (mem_cumulativeLevel α).mpr ⟨β, below, subset_refl _⟩

private theorem fixed_from_bounds {D : V} {f : Map D} (fragment : Fragment f) (transitive : IsTransitive D)
    (B x : Point D) (original : x.val ⊆ B.val) (image : (f x).val ⊆ B.val)
    (pointwise : ∀ z : Point D, z.val ∈ B.val → f z = z) : f x = x := by
  apply Subtype.ext
  apply mem_ext_iff.mpr
  intro z
  have reflects (h : z ∈ B.val) : z ∈ x.val ↔ z ∈ (f x).val := by
    let b : Point D := ⟨z, transitive.transitive _ B.property z h⟩
    have preserves := fragment.member b x
    rw [pointwise b h] at preserves
    exact preserves
  exact ⟨fun h => (reflects (image z h)).mpr h, fun h => (reflects (original z h)).mp h⟩

/-- A decoded map on an internally finite level is the identity when the
domain has enough distinct labels for the membership and power formulas.
The induction is over the model's own natural numbers. -/
theorem Witness.no_finite_level {D j U C : V} (w : Witness D j U C) (α : Ordinal V)
    (shape : D = cumulativeLevel (α : V)) (points : Fin 4 ↪ Point D) : (α : V) ∉ (ω : V) := by
  intro finite
  let ops := Turing.SetTheory.Coding.ZFModel.setOperations (V := V)
  obtain ⟨f, code⟩ := (is_map_iff_encodes ops).mp ((w.truth.codes j).mp w.moved.2)
  have transitive : IsTransitive D := shape.symm ▸ Turing.SetTheory.Rank.level_transitive α
  have closed {x z : V} (hx : x ∈ D) (sub : z ⊆ x) : z ∈ D := by
    obtain ⟨β, earlier, bound⟩ := (mem_cumulativeLevel α).mp (shape ▸ hx)
    exact shape.symm ▸ (mem_cumulativeLevel α).mpr ⟨β, earlier, subset_trans sub bound⟩
  let laws := fragment_of_truth w transitive closed points code
  have fixed (x : Point D) : At E j x.val x.val ↔ f x = x :=
    (code.at_iff x x.val).trans ⟨Subtype.ext, congrArg Subtype.val⟩
  have point (n : V) (below : n ∈ (α : V)) : cumulativeLevel n ∈ D := shape.symm ▸ level_in_level α below
  have invariant : ∀ n ∈ (ω : V), FixedBelow j (α : V) n := by
    refine naturalNumber_induction (FixedBelow j (α : V)) (fixedBelow_definable j (α : V)) ?_ ?_
    · intro _
      refine ⟨fun x hx => ?_, fun below => ?_⟩
      · rw [level_zero (V := V)] at hx
        exact (not_mem_empty hx).elim
      · let e : Point D := ⟨cumulativeLevel (0 : V), point 0 below⟩
        exact (fixed e).mpr (Subtype.ext ((laws.empty e level_zero).trans level_zero.symm))
    · intro n hn ih bound
      have nLe : n ⊆ (α : V) := fun z hz => bound z (mem_succ_iff.mpr (.inr hz))
      have nIn : n ∈ (α : V) := bound n (mem_succ_self n)
      have previous := ih nLe
      let old : Point D := ⟨cumulativeLevel n, point n nIn⟩
      have oldFixed : f old = old := (fixed old).mp (previous.2 nIn)
      let β : Ordinal V := (IsOrdinal.nat hn).toOrdinal
      have asPower : cumulativeLevel (SetTheory.succ n) = ℘ old.val := Turing.SetTheory.Rank.level_succ β
      refine ⟨fun x hx => ?_, fun below => ?_⟩
      · have belongs : x ∈ D := shape.symm ▸ cumulativeLevel_mono (a := β.succ) (b := α) bound x hx
        let value : Point D := ⟨x, belongs⟩
        have original : value.val ⊆ old.val := mem_power_iff.mp (asPower ▸ hx)
        have image : (f value).val ⊆ old.val := oldFixed ▸ laws.subset value old original
        exact (fixed value).mpr (fixed_from_bounds laws transitive old value original image
          (fun z hz => (fixed z).mp (previous.1 z.val hz)))
      · let next : Point D := ⟨cumulativeLevel (SetTheory.succ n), point _ below⟩
        have power := laws.power old next asPower
        rw [oldFixed, ← asPower] at power
        exact (fixed next).mpr (Subtype.ext power)
  obtain ⟨p, hp, moved, _⟩ := w.moved.1
  exact moved ((invariant α finite (subset_refl _)).1 p (shape ▸ hp))

end Turing.SetTheory.RankStatement
