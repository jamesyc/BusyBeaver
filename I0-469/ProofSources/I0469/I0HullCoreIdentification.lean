module
public import I0469.I0HullCoreOrdinals
public import I0469.CollapseClassIdentification

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible)
open RelativeHierarchy
open MembershipFormula (lower)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The collapse of the elementary union of fixed hulls has the
same carrier, ordinals, and relative hierarchy as the full model. -/
theorem Witness.identify_hull_core {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (x : V) :
    CollapsedHullCore X history x ↔ RelativeConstructible X x := by
  letI := class_zf X
  letI := w.hull_core_zf closed clock pairs onto states
  let C := carrierPoint X
  let Core := Subtype (CollapsedHullCore X history)
  obtain ⟨f, reads, elementary⟩ := w.hull_core_preserves_formulas closed clock pairs onto states
  have baseMem : X ∈ insert X X := mem_insert.mpr (.inl rfl)
  let carrier : FixedHullPoint X history := ⟨C, w.fixed_hull_contains_base closed clock pairs onto states X baseMem⟩
  letI : Nonempty Core := ⟨f carrier⟩
  have fixed : (f carrier).val = X := w.hull_core_fixes_carrier closed clock pairs onto states baseMem (reads carrier)
  have transitive : IsTransitive X := w.carrier.symm ▸ RankStage.level_transitive w.heightOrdinal.toOrdinal.succ
  have source : ∀ y : ConstructiblePoint X, RelativeConstructible C y := fun y =>
    (TransitiveClass.constructible_iff C transitive (class_ordinal X)
      (definableSubsets_val (P := RelativeConstructible X)) y).mpr y.property
  let φ := lower internallyConstructible id Empty.elim
  have transfer : φ.eval (domainMemClass X) ![C] ↔ φ.eval (· ∈ ·) ![f carrier] := by
    simpa only [Matrix.vec_single_eq_const, Function.comp_def] using elementary φ ![carrier]
  have target := transfer.mp ((internallyConstructible_eval C).mpr source)
  have baseTransitive : IsTransitive (f carrier).val := fixed.symm ▸ transitive
  have identifies := identify_internally_constructible (f carrier) baseTransitive
    (w.hull_core_contains_ordinals closed clock pairs onto states) target x
  simpa only [fixed] using identifies

end PalomarI0469.I0Witness
