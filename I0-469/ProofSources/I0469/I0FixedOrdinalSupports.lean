module
public import I0469.I0FixedHullOrdinals
import Mathlib.Tactic.FinCases

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (relativeConstructibleStage mem_ofNat_iff)
open RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def FixedByIteration (X history a : V) : Prop :=
  ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) a a

def fixedByIterationDef : SetTheorySemisentence 3 :=
  “X history a. ∃ N, !isω N ∧ ∀ n ∈ N, ∃ state U,
    !znth.dfn state history n ∧ !kpair.π₁.dfn U state ∧ !I0Theory.ultrapowerEmbeddingDef X U a a”

theorem fixedByIteration_defines : ℒₛₑₜ-relation₃[V] FixedByIteration via fixedByIterationDef := by
  have edge : Defined (fun v : Fin 4 → V => MapAt (v 0) (v 1) (v 2) (v 3)) I0Theory.ultrapowerEmbeddingDef := by
    refine .mk fun v => ?_
    have shape : (![v 0,v 1,v 2,v 3] : Fin 4 → V) = v := by
      funext i
      fin_cases i <;> rfl
    simp [MapAt, shape]
  exact .mk fun v => by simp [fixedByIterationDef, FixedByIteration,
    ω.defined.iff, znth.defined.iff, kpair.π₁.defined.iff, edge.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

@[expose] def CommonFixedOrdinal (X history a : V) : Prop := IsOrdinal a ∧ FixedByIteration X history a

def commonFixedOrdinalDef : SetTheorySemisentence 3 :=
  “X history a. !IsOrdinal.dfn a ∧ !fixedByIterationDef X history a”

theorem commonFixedOrdinal_defines : ℒₛₑₜ-relation₃[V] CommonFixedOrdinal via commonFixedOrdinalDef :=
  .mk fun v => by simp [commonFixedOrdinalDef, CommonFixedOrdinal, IsOrdinal.defined.iff, fixedByIteration_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The embedding fixes an internally finite tuple whenever it fixes
the entries. The internal length can be nonstandard. -/
theorem Witness.fixes_parameter_tuple {height κ W X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (state : Witness height κ W X U graph)
    (s : ConstructiblePoint X) (seq : Seq s) (finite : lh s ∈ (ω : ConstructiblePoint X))
    (fixed : ∀ i ∈ lh s, MapAt X U (znth s i).val (znth s i).val) : MapAt X U s.val s.val := by
  have slotNatural (i : ConstructiblePoint X) (hi : i ∈ lh s) : i ∈ (ω : ConstructiblePoint X) :=
    (show IsTransitive (ω : ConstructiblePoint X) from inferInstance).transitive _ finite i hi
  obtain ⟨image, len, reads⟩ := SetTheoryMap.sequence state.classMap_elementary seq
    (state.classMap_fixes_naturals _ finite) (fun i hi => state.classMap_fixes_naturals i (slotNatural i hi))
  have same : state.classMap s = s := by
    apply image.lh_ext seq len
    intro i a b left right
    have hi := seq.lt_lh_of_mem right
    have stays : state.classMap (znth s i) = znth s i := Subtype.ext
      (state.classMap_value (znth s i) (znth s i).val (fixed i hi))
    rw [← image.znth_eq_of_mem left, ← seq.znth_eq_of_mem right, reads i hi, stays]
  simpa only [same] using state.classMap_at s

theorem fixed_parameter_tuple {height W X history : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (s : ConstructiblePoint X) (seq : Seq s) (finite : lh s ∈ (ω : ConstructiblePoint X))
    (fixed : ∀ i ∈ lh s, FixedByIteration X history (znth s i).val) : FixedByIteration X history s.val := by
  intro n hn
  obtain ⟨_, state⟩ := (states n hn).2
  exact state.fixes_parameter_tuple s seq finite fun i hi => fixed i hi n hn

theorem fixed_ordinal_support {height W X history : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (s : ConstructiblePoint X) (seq : Seq s) (finite : lh s ∈ (ω : ConstructiblePoint X))
    (fixed : ∀ i ∈ lh s, CommonFixedOrdinal X history (znth s i).val) : FixedByIteration X history s.val :=
  fixed_parameter_tuple states s seq finite (fun i hi => (fixed i hi).2)

/-- Pack finitely many supports for a standard first-order formula
into a single parameter fixed at every time. -/
theorem pack_fixed_parameters {height W X history : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) {k : Nat}
    (params : Fin k → ConstructiblePoint X) (fixed : ∀ i, FixedByIteration X history (params i).val) :
    ∃ s : ConstructiblePoint X, FixedByIteration X history s.val ∧
      ∀ i : Fin k, znth s (i.val : ConstructiblePoint X) = params i := by
  let Point := ConstructiblePoint X
  let s := vecToSeq params
  have seq : Seq s := vecToSeq_seq params
  have length : lh s = (k : Point) := lh_vecToSeq params
  have read (i : Fin k) : znth s (i.val : Point) = params i := seq.znth_eq_of_mem (mem_vectoSeq params i)
  have stable : FixedByIteration X history s.val := by
    apply fixed_parameter_tuple states s seq (length.symm ▸ ofNat_mem_ω k)
    intro j hj
    obtain ⟨i, rfl⟩ := mem_ofNat_iff.mp (length ▸ hj)
    rw [read i]
    exact fixed i
  exact ⟨s, stable, read⟩

/-- The fixed-hull stability theorem applies to a support specified
by a finite tuple of common fixed ordinals. -/
theorem Witness.ordinals_stabilize_on_ordinal_support {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n)))
    {index s : ConstructiblePoint X} (fixedIndex : CommonFixedOrdinal X history index.val) :
    letI := class_zf X
    Seq s → lh s ∈ (ω : ConstructiblePoint X) →
    (∀ i ∈ lh s, CommonFixedOrdinal X history (znth s i).val) →
    let C := carrierPoint X
    let H := definableHull (insert s (insert C C)) (relativeConstructibleStage C index)
    ∀ a ∈ H, IsOrdinal a → ∃ n ∈ (ω : ConstructiblePoint X), ∀ m ∈ (ω : ConstructiblePoint X), n ∈ m →
      MapAt X (kpair.π₁ (znth history m.val)) a.val a.val := by
  letI := class_zf X
  dsimp only
  intro seq finite supported
  exact w.fixed_hull_ordinals_stabilize closed start each index s fixedIndex.2
    (fixed_ordinal_support (fun n hn => (each n hn).1) s seq finite supported)

end PalomarI0469.I0Witness
