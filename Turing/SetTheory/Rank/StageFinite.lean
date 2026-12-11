module
public import Turing.SetTheory.Rank.StagePairing
public import Turing.SetTheory.Graphs.FoundationSyntax

@[expose] public section

/-! A represented binary-elementary map fixes every internally finite level.
The induction predicate refers to its actual native graph, so internal
natural-number induction applies without an external finiteness assumption. -/
namespace Turing.SetTheory.Rank.Stage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Classes.FiniteGame
open Turing.SetTheory.Graphs
open Turing.SetTheory.Rank
open Turing.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x∈y)

theorem level_zero : cumulativeLevel (0 : V) = ∅ := by
  apply mem_ext_iff.mpr
  intro x
  change x ∈ cumulativeLevel ((⊥ : Ordinal V) : V) ↔ x ∈ (∅ : V)
  rw [mem_cumulativeLevel]
  simp

private def allF {n} (p : Formula (n+1)) : Formula n := .imp (.ex (.imp p .bot)) .bot
private theorem all_eval {n A} (R : Relation A) (p : Formula (n+1)) (v : Fin n → A) :
    (allF p).eval R v ↔ ∀ x, p.eval R (Fin.cases x v) := by classical simp [allF,Formula.eval]
private def subF {n} (x y : Fin n) : Formula n := allF (.imp (.mem 0 x.succ) (.mem 0 y.succ))
private theorem sub_eval (α : Ordinal V) {n} (x y : Fin n) (v : Fin n → Point (cumulativeLevel α.val)) :
    (subF x y).eval (relation _) v ↔ (v x).val⊆(v y).val := by
  simp only [subF,all_eval,Formula.eval,Fin.cases_zero,Fin.cases_succ,relation]
  exact ⟨fun h z hz => h ⟨z,(Turing.SetTheory.Rank.level_transitive α).transitive _ (v x).property z hz⟩ hz,
    fun h z hz => h z.val hz⟩
private def emptyF : Formula 2 := allF (.imp (.mem 0 1) .bot)
private theorem empty_eval (α : Ordinal V) (x y : Point (cumulativeLevel α.val)) :
    emptyF.eval (relation _) (two x y) ↔ x.val=∅ := by
  simp only [emptyF,all_eval,Formula.eval,Fin.cases_zero,two,Fin.cases_succ,relation]
  constructor
  · intro h
    exact mem_ext_iff.mpr (fun z => ⟨fun hz => (h ⟨z,(Turing.SetTheory.Rank.level_transitive α).transitive _ x.property z hz⟩ hz).elim,
      fun hz => (not_mem_empty hz).elim⟩)
  · intro same z hz; exact not_mem_empty (same ▸ hz)
private def powerF : Formula 2 := allF (andF
  (.imp (.mem 0 2) (subF 0 1)) (.imp (subF 0 1) (.mem 0 2)))
private theorem power_eval (α : Ordinal V) (x y : Point (cumulativeLevel α.val)) :
    powerF.eval (relation _) (two x y) ↔ y.val=℘ x.val := by
  simp only [powerF,all_eval,and_eval,Formula.eval,sub_eval α,
    Fin.cases_zero,two,Fin.cases_succ,relation]
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro z
    rw [mem_power_iff]
    constructor
    · intro hz; exact (h ⟨z,(Turing.SetTheory.Rank.level_transitive α).transitive _ y.property z hz⟩).1 hz
    · intro hz
      obtain ⟨β,below,bound⟩ := (mem_cumulativeLevel α).mp x.property
      have inside := (mem_cumulativeLevel α).mpr ⟨β,below,subset_trans hz bound⟩
      exact (h ⟨z,inside⟩).2 hz
  · intro same z
    exact ⟨fun hz => mem_power_iff.mp (same ▸ hz),fun hz => same.symm ▸ mem_power_iff.mpr hz⟩

private theorem binary_fragment (α : Ordinal V) (f : Point (cumulativeLevel α.val) → Point (cumulativeLevel α.val))
    (binary : BinaryAgreement (relation _) f) :
    (∀ x y, x.val∈y.val ↔ (f x).val∈(f y).val) ∧
    (∀ x y, x.val⊆y.val → (f x).val⊆(f y).val) ∧
    (∀ x, x.val=∅ → (f x).val=∅) ∧
    (∀ x y, y.val=℘ x.val → (f y).val=℘ (f x).val) := by
  refine ⟨fun x y => binary (.mem 0 1) x y,?_,?_,?_⟩
  · intro x y h
    exact (sub_eval α 0 1 (two (f x) (f y))).mp
      ((binary (subF 0 1) x y).mp ((sub_eval α 0 1 (two x y)).mpr h))
  · intro x h
    exact (empty_eval α (f x) (f x)).mp ((binary emptyF x x).mp ((empty_eval α x x).mpr h))
  · intro x y h
    exact (power_eval α (f x) (f y)).mp ((binary powerF x y).mp ((power_eval α x y).mpr h))

private def FixedBelow (g α n : V) :=
  n⊆α → (∀ x∈cumulativeLevel n, ⟨x,x⟩ₖ ∈ g) ∧
    (n∈α → ⟨cumulativeLevel n, cumulativeLevel n⟩ₖ ∈ g)
private theorem fixedBelow_definable (g α : V) : ℒₛₑₜ-predicate (FixedBelow g α) := by
  unfold FixedBelow
  have edge := (at_defines (V := V)).to_definable
  have level := cumulativeLevel_defined (V := V)
  definability

theorem binary_no_finite_level (α : Ordinal V) (g : V)
    (f : Point (cumulativeLevel α.val) → Point (cumulativeLevel α.val))
    (graph : ∀ x y, ⟨x.val,y.val⟩ₖ ∈ g ↔ y=f x)
    (binary : BinaryAgreement (relation _) f) (moved : ∃ x, f x≠x) : α.val∉(ω : V) := by
  intro finite
  obtain ⟨member,subset,empty,power⟩ := binary_fragment α f binary
  have fixed (x : Point (cumulativeLevel α.val)) : ⟨x.val,x.val⟩ₖ ∈ g ↔ f x=x :=
    (graph x x).trans eq_comm
  have point (n : V) (below : n∈α.val) : cumulativeLevel n∈cumulativeLevel α.val :=
    (mem_cumulativeLevel α).mpr ⟨n,below,subset_refl _⟩
  have fixed_of_bounds (B x : Point (cumulativeLevel α.val))
      (original : x.val⊆B.val) (image : (f x).val⊆B.val)
      (pointwise : ∀ z : Point (cumulativeLevel α.val), z.val∈B.val → f z=z) : f x=x := by
    apply Subtype.ext
    apply mem_ext_iff.mpr
    intro z
    have reflects (hz : z∈B.val) : z∈x.val ↔ z∈(f x).val := by
      let b : Point (cumulativeLevel α.val) := ⟨z,(Turing.SetTheory.Rank.level_transitive α).transitive _ B.property z hz⟩
      have preserves := member b x
      rw [pointwise b hz] at preserves
      exact preserves
    exact ⟨fun h => (reflects (image z h)).mpr h,fun h => (reflects (original z h)).mp h⟩
  have invariant : ∀ n∈(ω : V), FixedBelow g α.val n := by
    refine naturalNumber_induction (FixedBelow g α.val) (fixedBelow_definable g α.val) ?_ ?_
    · intro _
      refine ⟨fun x hx => ?_,fun below => ?_⟩
      · rw [level_zero] at hx
        exact (not_mem_empty hx).elim
      · let e : Point (cumulativeLevel α.val) := ⟨cumulativeLevel (0 : V),point 0 below⟩
        exact (fixed e).mpr (Subtype.ext ((empty e level_zero).trans
          level_zero.symm))
    · intro n hn ih bound
      have nLe : n⊆α.val := fun z hz => bound z (mem_succ_iff.mpr (.inr hz))
      have nIn : n∈α.val := bound n (mem_succ_self n)
      have previous := ih nLe
      let old : Point (cumulativeLevel α.val) := ⟨cumulativeLevel n,point n nIn⟩
      have oldFixed : f old=old := (fixed old).mp (previous.2 nIn)
      let β : Ordinal V := (IsOrdinal.nat hn).toOrdinal
      have asPower : cumulativeLevel (SetTheory.succ n)=℘ old.val := Turing.SetTheory.Rank.level_succ β
      refine ⟨fun x hx => ?_,fun below => ?_⟩
      · have belongs : x∈cumulativeLevel α.val := cumulativeLevel_mono (a := β.succ) (b := α) bound x hx
        let value : Point (cumulativeLevel α.val) := ⟨x,belongs⟩
        have original : value.val⊆old.val := mem_power_iff.mp (asPower ▸ hx)
        have image : (f value).val⊆old.val := oldFixed ▸ subset value old original
        exact (fixed value).mpr (fixed_of_bounds old value original image
          (fun z hz => (fixed z).mp (previous.1 z.val hz)))
      · let next : Point (cumulativeLevel α.val) := ⟨cumulativeLevel (SetTheory.succ n),point _ below⟩
        have preserves := power old next asPower
        rw [oldFixed,←asPower] at preserves
        exact (fixed next).mpr (Subtype.ext preserves)
  obtain ⟨x,changed⟩ := moved
  exact changed ((fixed x).mp ((invariant α.val finite (subset_refl _)).1 x.val x.property))

noncomputable def pairing_of_binary (α : Ordinal V) (g : V)
    (f : Point (cumulativeLevel α.val) → Point (cumulativeLevel α.val))
    (graph : ∀ x y, ⟨x.val,y.val⟩ₖ ∈ g ↔ y=f x)
    (binary : BinaryAgreement (relation _) f) (moved : ∃ x, f x≠x) :
    PairCoding (relation (cumulativeLevel α.val)) :=
  infinite_pairing α (le_of_not_gt (binary_no_finite_level α g f graph binary moved))

end Turing.SetTheory.Rank.Stage
