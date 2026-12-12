module
public import Turing.SetTheory.Classes.Coded.Sequences

public section

open Turing.SetTheory.Classes (class_mem)

open Turing.SetTheory.Coding.FormulaWords

open Turing.OmegaInterpretation

open Turing.SetTheory
open Turing.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace Turing.SetTheory.RankStage

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank (cumulativeLevel)
open Turing.SetTheory.RelativeHierarchy (pair_at_limit)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] noncomputable def taggedPair (left right A B : V) : V :=
  repl (fun x => ⟨left, x⟩ₖ) (by definability) A ∪ repl (fun x => ⟨right, x⟩ₖ) (by definability) B

theorem mem_taggedPair {left right A B q : V} :
    q ∈ taggedPair left right A B ↔ (∃ a ∈ A, q = ⟨left, a⟩ₖ) ∨ (∃ b ∈ B, q = ⟨right, b⟩ₖ) := by
  simp only [taggedPair, mem_union_iff, repl_spec]

theorem taggedPair_injective {left right A B C D : V} (disjoint : left ≠ right)
    (same : taggedPair left right A B = taggedPair left right C D) : A = C ∧ B = D := by
  have first {aTag bTag A B C D : V} (different : aTag ≠ bTag)
      (eq : taggedPair aTag bTag A B = taggedPair aTag bTag C D) : A ⊆ C := by
    intro a ha
    have entry : (⟨aTag, a⟩ₖ : V) ∈ taggedPair aTag bTag C D :=
      eq ▸ mem_taggedPair.mpr (.inl ⟨a, ha, rfl⟩)
    rcases mem_taggedPair.mp entry with ⟨c, hc, matching⟩ | ⟨_, _, conflict⟩
    · exact (kpair_inj matching).2.symm ▸ hc
    · exact (different (kpair_inj conflict).1).elim
  have swap (a b : V) : taggedPair left right a b = taggedPair right left b a := by
    unfold taggedPair
    exact union_comm _ _
  have swapped := (swap A B).symm.trans (same.trans (swap C D))
  exact ⟨subset_antisymm (first disjoint same) (first disjoint same.symm),
    subset_antisymm (first disjoint.symm swapped) (first disjoint.symm swapped.symm)⟩

/-- Store two subsets of the limit rank as one subset of that rank.
Both tagged parts consist of ordered pairs in the lower rank. -/
theorem taggedPair_rank (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ) {left right A B : V}
    (leftIn : left ∈ cumulativeLevel (γ : V)) (rightIn : right ∈ cumulativeLevel (γ : V))
    (aIn : A ∈ cumulativeLevel (γ.succ : V)) (bIn : B ∈ cumulativeLevel (γ.succ : V)) :
    taggedPair left right A B ∈ cumulativeLevel (γ.succ : V) := by
  rw [Turing.SetTheory.Rank.level_succ, mem_power_iff] at aIn bIn ⊢
  intro p hp
  rcases mem_taggedPair.mp hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact pair_at_limit γ closed leftIn (aIn a ha)
  · exact pair_at_limit γ closed rightIn (bIn b hb)

theorem taggedPair_definable (left right : V) : ℒₛₑₜ-function₂[V] (taggedPair left right) := by
  let describes (out A B : V) := ∀ q, q ∈ out ↔
    (∃ a ∈ A, q = (⟨left, a⟩ₖ : V)) ∨ (∃ b ∈ B, q = (⟨right, b⟩ₖ : V))
  have graph : ℒₛₑₜ-relation₃[V] describes := by unfold describes; definability
  exact graph.of_iff fun v => ⟨fun eq q => eq.symm ▸ mem_taggedPair,
    fun reads => mem_ext_iff.mpr fun q => (reads q).trans mem_taggedPair.symm⟩

/-- Code a relation on the carrier by a subset of the carrier, so its
code belongs to the double-successor rank on which the embedding acts. -/
@[expose] noncomputable def encodedRelation (X left right R : V) : V :=
  sep X (fun q => ∃ a b : V, (⟨a, b⟩ₖ : V) ∈ R ∧ q = taggedPair left right a b) (by
    letI := taggedPair_definable left right
    definability)

theorem encodedRelation_subset (X left right R : V) : encodedRelation X left right R ⊆ X :=
  fun _ inside => (mem_sep_iff.mp inside).1

theorem encodedRelation_reads {X left right R a b : V} (disjoint : left ≠ right)
    (codeIn : taggedPair left right a b ∈ X) :
    taggedPair left right a b ∈ encodedRelation X left right R ↔ (⟨a, b⟩ₖ : V) ∈ R := by
  rw [encodedRelation, mem_sep_iff]
  constructor
  · rintro ⟨_, x, y, related, eq⟩
    obtain ⟨rfl, rfl⟩ := taggedPair_injective disjoint eq
    exact related
  · exact fun related => ⟨codeIn, a, b, related, rfl⟩

/-- The index-tag form stores the index by tagging its singleton. -/
noncomputable def tagged (left right index content : V) : V := taggedPair left right {index} content

theorem mem_tagged (left right index content q : V) :
    q ∈ tagged left right index content ↔ q = ⟨left, index⟩ₖ ∨ ∃ a ∈ content, q = ⟨right, a⟩ₖ := by
  simp [tagged, mem_taggedPair]

theorem tagged_injective {left right a b A B : V} (disjoint : left ≠ right)
    (same : tagged left right a A = tagged left right b B) : a = b ∧ A = B := by
  obtain ⟨singletons, contents⟩ := taggedPair_injective disjoint (show taggedPair left right {a} A = taggedPair left right {b} B from same)
  exact ⟨mem_singleton_iff.mp (singletons ▸ (mem_singleton_iff.mpr rfl : a ∈ ({a} : V))), contents⟩

theorem tagged_rank (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ) {left right i A : V}
    (leftIn : left ∈ cumulativeLevel (γ : V)) (rightIn : right ∈ cumulativeLevel (γ : V))
    (iIn : i ∈ cumulativeLevel (γ : V)) (aIn : A ∈ cumulativeLevel (γ.succ : V)) :
    tagged left right i A ∈ cumulativeLevel (γ.succ : V) := by
  have singleton : ({i} : V) ∈ cumulativeLevel (γ.succ : V) := by
    rw [Turing.SetTheory.Rank.level_succ, mem_power_iff]
    intro a ha
    exact (mem_singleton_iff.mp ha).symm ▸ iIn
  exact taggedPair_rank γ closed leftIn rightIn singleton aIn

/-- A family of subsets of the carrier is stored as one subset of the
carrier using the natural-number tag. The family itself can have higher rank. -/
noncomputable def taggedFamily (X family : V) : V :=
  sep X (fun q => ∃ i ∈ (ω : V), ∃ A t : V, (⟨i, A⟩ₖ : V) ∈ family ∧ t ∈ A ∧ q = tagged 0 1 i t) (by
    letI := taggedPair_definable (0 : V) 1
    unfold tagged
    definability)

theorem taggedFamily_subset (X family : V) : taggedFamily X family ⊆ X :=
  fun _ member => (mem_sep_iff.mp member).1

theorem taggedFamily_reads {X family i t A : V} (function : IsFunction family) (iIn : i ∈ (ω : V))
    (value : (⟨i, A⟩ₖ : V) ∈ family) (code : tagged 0 1 i t ∈ X) :
    tagged 0 1 i t ∈ taggedFamily X family ↔ t ∈ A := by
  simp only [taggedFamily, mem_sep_iff]
  constructor
  · rintro ⟨_, j, _, B, u, atB, inside, same⟩
    obtain ⟨rfl, rfl⟩ := tagged_injective (SetTheory.zero_ne_one (V := V)) same
    exact IsFunction.unique (hf := function) atB value ▸ inside
  · exact fun hx => ⟨code, i, iIn, A, t, value, hx, rfl⟩

@[expose] def taggedPairDef : SetTheorySemisentence 5 :=
  “q left right A B. ∀ t, t ∈ q ↔ (∃ a ∈ A, !kpair.dfn t left a) ∨ (∃ b ∈ B, !kpair.dfn t right b)”

theorem taggedPair_defines :
    DefinedFunction (fun v : Fin 4 → V => taggedPair (v 0) (v 1) (v 2) (v 3)) taggedPairDef := by
  refine .mk fun v => ?_
  change taggedPairDef.Evalb v ↔ v 0 = taggedPair (v 1) (v 2) (v 3) (v 4)
  rw [mem_ext_iff]
  simp [taggedPairDef, mem_taggedPair, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

private def DecodesCarrierPair (C p y : V) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, p = taggedPair 0 1 a b ∧ y = (⟨a,b⟩ₖ : V)

private def decodesCarrierPairDef : SetTheorySemisentence 3 :=
  “C p y. ∃ z o, !isEmpty z ∧ !succ.dfn o z ∧ ∃ a ∈ C, ∃ b ∈ C,
    !taggedPairDef p z o a b ∧ !kpair.dfn y a b”

private theorem empty_defines : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
  .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))

private theorem decodesCarrierPair_defines : ℒₛₑₜ-relation₃[V] DecodesCarrierPair via decodesCarrierPairDef :=
  .mk fun v => by simp [decodesCarrierPairDef, DecodesCarrierPair, empty_defines.iff, succ.defined.iff,
    taggedPair_defines.iff, kpair.defined.iff, zero_def, (show SetTheory.succ (∅ : V) = 1 from rfl),
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def ReadsCarrierPair (C p y : V) : Prop :=
  DecodesCarrierPair C p y ∨ ((¬∃ z, DecodesCarrierPair C p z) ∧ y = (⟨(0 : V),0⟩ₖ : V))

private def readsCarrierPairDef : SetTheorySemisentence 3 :=
  “C p y. !decodesCarrierPairDef C p y ∨ ((¬∃ x, !decodesCarrierPairDef C p x) ∧ ∃ z, !isEmpty z ∧ !kpair.dfn y z z)”

private theorem readsCarrierPair_defines : ℒₛₑₜ-relation₃[V] ReadsCarrierPair via readsCarrierPairDef :=
  .mk fun v => by simp [readsCarrierPairDef, ReadsCarrierPair, decodesCarrierPair_defines.iff, empty_defines.iff,
    kpair.defined.iff, zero_def, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The decoding graph is specified by the carrier alone. -/
def CarrierSquareChart (C g : V) : Prop :=
  ∀ r, r ∈ g ↔ ∃ p ∈ C, ∃ y ∈ C ×ˢ C, r = (⟨p,y⟩ₖ : V) ∧ ReadsCarrierPair C p y

def carrierSquareChartDef : SetTheorySemisentence 2 :=
  “C g. ∃ square, !prod.dfn square C C ∧ ∀ r,
    r ∈ g ↔ ∃ p ∈ C, ∃ y ∈ square, !kpair.dfn r p y ∧ !readsCarrierPairDef C p y”

theorem carrierSquareChart_defines : ℒₛₑₜ-relation[V] CarrierSquareChart via carrierSquareChartDef :=
  .mk fun v => by simp [carrierSquareChartDef, CarrierSquareChart, prod.defined.iff, kpair.defined.iff,
    readsCarrierPair_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem carrierSquareChart_unique {C f g : V} (first : CarrierSquareChart C f) (second : CarrierSquareChart C g) : f = g :=
  mem_ext_iff.mpr fun r => (first r).trans (second r).symm

section ClassCarrier

open Turing.SetTheory.RelativeHierarchy

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

theorem class_taggedPair_val (left right a b : Point) :
    (taggedPair left right a b).val = taggedPair left.val right.val a.val b.val := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_taggedPair]
  constructor
  · intro hx
    let p : Point := ⟨x, class_mem (taggedPair left right a b).property hx⟩
    rcases mem_taggedPair.mp (show p ∈ taggedPair left right a b from hx) with ⟨y, hy, eq⟩ | ⟨y, hy, eq⟩
    · exact .inl ⟨y.val, hy, (congrArg Subtype.val eq).trans (class_kpair_val left y)⟩
    · exact .inr ⟨y.val, hy, (congrArg Subtype.val eq).trans (class_kpair_val right y)⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · let q : Point := ⟨y, class_mem a.property hy⟩
      have h : (⟨left, q⟩ₖ : Point) ∈ taggedPair left right a b := mem_taggedPair.mpr (.inl ⟨q, hy, rfl⟩)
      exact class_kpair_val left q ▸ h
    · let q : Point := ⟨y, class_mem b.property hy⟩
      have h : (⟨right, q⟩ₖ : Point) ∈ taggedPair left right a b := mem_taggedPair.mpr (.inr ⟨q, hy, rfl⟩)
      exact class_kpair_val right q ▸ h

/-- Two carrier parameters can be passed as one. The decoding graph is
a set of the constructible class. -/
theorem class_carrier_square_decoding (C : Point) (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C.val = cumulativeLevel (γ.succ : V)) :
    ∃ g ∈ (C ×ˢ C) ^ C, range g = C ×ˢ C ∧ CarrierSquareChart C g := by
  let code (a b : Point) := taggedPair (0 : Point) 1 a b
  have codeIn (a b : Point) (ha : a ∈ C) (hb : b ∈ C) : code a b ∈ C := by
    change (taggedPair (0 : Point) 1 a b).val ∈ C.val
    rw [class_taggedPair_val, show (0 : Point).val = (0 : V) from TransitiveClass.ofNat_val 0,
      show (1 : Point).val = (1 : V) from TransitiveClass.ofNat_val 1, carrier]
    exact taggedPair_rank γ closed (naturals _ (ofNat_mem_ω 0)) (naturals _ (ofNat_mem_ω 1))
      (carrier ▸ (show a.val ∈ C.val from ha)) (carrier ▸ (show b.val ∈ C.val from hb))
  let zero := (0 : Point)
  have zeroIn : zero ∈ C := by
    change zero.val ∈ C.val
    rw [show zero.val = (0 : V) from TransitiveClass.ofNat_val 0, carrier, Turing.SetTheory.Rank.level_succ, mem_power_iff, zero_def]
    exact empty_subset _
  let fallback : Point := ⟨zero, zero⟩ₖ
  let decodes (p y : Point) := ∃ a ∈ C, ∃ b ∈ C, p = code a b ∧ y = (⟨a, b⟩ₖ : Point)
  let select (p y : Point) := decodes p y ∨ ((¬∃ z, decodes p z) ∧ y = fallback)
  have selectedDef : ℒₛₑₜ-relation select := by
    letI := (readsCarrierPair_defines (V := Point)).to_definable
    exact DefinableRel₃.comp (P := ReadsCarrierPair) (DefinableFunction.const C)
      (DefinableFunction.projection 0) (DefinableFunction.projection 1)
  have total (p : Point) (_ : p ∈ C) : ∃! y, select p y := by
    by_cases present : ∃ z, decodes p z
    · obtain ⟨y, a, ha, b, hb, eq, rfl⟩ := present
      have decoded : decodes p (⟨a, b⟩ₖ : Point) := ⟨a, ha, b, hb, eq, rfl⟩
      refine ⟨_, .inl decoded, fun z hz => ?_⟩
      obtain ⟨u, _, v, _, other, rfl⟩ := hz.resolve_right (fun h => h.1 ⟨_, decoded⟩)
      obtain ⟨rfl, rfl⟩ := taggedPair_injective (SetTheory.zero_ne_one (V := Point)) (eq.symm.trans other)
      rfl
    · have none (y : Point) : ¬decodes p y := fun h => present ⟨y, h⟩
      simp [select, present, none, existsUnique_eq]
  have bounded (p : Point) (_ : p ∈ C) (y : Point) (h : select p y) : y ∈ C ×ˢ C := by
    rcases h with ⟨a, ha, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact mem_prod_iff.mpr ⟨a, ha, b, hb, rfl⟩
    · exact mem_prod_iff.mpr ⟨zero, zeroIn, zero, zeroIn, rfl⟩
  obtain ⟨g, function, reads⟩ := Turing.SetTheory.Graphs.relation_graph_exists C (C ×ˢ C) select selectedDef total bounded
  refine ⟨g, function, mem_ext_iff.mpr (fun y => ?_), ?_⟩
  · constructor
    · rintro h
      obtain ⟨a, edge⟩ := mem_range_iff.mp h
      exact (mem_of_mem_functions function edge).2
    · rintro h
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp h
      exact mem_range_of_kpair_mem ((reads (code a b) (codeIn a b ha hb) _).mpr (.inl ⟨a, ha, b, hb, rfl, rfl⟩))
  · intro r
    constructor
    · intro inside
      obtain ⟨p, hp, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function function r inside)
      exact ⟨p, hp, y, hy, rfl, (reads p hp y).mp inside⟩
    · rintro ⟨p, hp, y, _, rfl, hit⟩
      exact (reads p hp y).mpr hit

theorem class_carrier_square (C : Point) (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C.val = cumulativeLevel (γ.succ : V)) :
    ∃ g ∈ (C ×ˢ C) ^ C, range g = C ×ˢ C := by
  obtain ⟨g, fn, onto, _⟩ := class_carrier_square_decoding C γ closed naturals carrier
  exact ⟨g, fn, onto⟩

end ClassCarrier

end Turing.SetTheory.RankStage
