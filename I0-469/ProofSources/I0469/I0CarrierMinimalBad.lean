module
public import I0469.I0CarrierLimitTail
public import I0469.I0CarrierDiagramDefinition
public import I0469.ConstructibleMapOperations

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines mem_cumulativeLevel)
open RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

/-- A bad point at time zero has a value in the specified cumulative
level. Using levels keeps the least-bad argument independent of an
extra definition of the rank function. -/
@[expose] def HasBadLevel (C maps level : V) : Prop :=
  ∃ x ∈ C, x ∈ cumulativeLevel level ∧ CarrierBad C maps (⟨(0 : V), x⟩ₖ : V)

def hasBadLevelDef : SetTheorySemisentence 3 :=
  “C maps a. ∃ level z, !cumulativeLevelDef level a ∧ !isEmpty z ∧ ∃ x ∈ C, x ∈ level ∧
    ∃ p, !kpair.dfn p z x ∧ !carrierBadDef C maps p”

theorem hasBadLevel_defines : ℒₛₑₜ-relation₃[V] HasBadLevel via hasBadLevelDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [hasBadLevelDef, HasBadLevel, cumulativeLevel_defines.iff,
    empty.iff, kpair.defined.iff, carrierBad_defines.iff, zero_def, eq_comm, Matrix.vec_single_eq_const,
    Matrix.comp_vecCons', Function.comp_def]

@[expose] def LeastBadLevel (C maps level : V) : Prop :=
  IsOrdinal level ∧ HasBadLevel C maps level ∧ ∀ u ∈ level, ¬ HasBadLevel C maps u

def leastBadLevelDef : SetTheorySemisentence 3 :=
  “C maps a. !IsOrdinal.dfn a ∧ !hasBadLevelDef C maps a ∧ ∀ u ∈ a, ¬ !hasBadLevelDef C maps u”

theorem leastBadLevel_defines : ℒₛₑₜ-relation₃[V] LeastBadLevel via leastBadLevelDef :=
  .mk fun v => by simp [leastBadLevelDef, LeastBadLevel, IsOrdinal.defined.iff, hasBadLevel_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem least_bad_level_exists {C maps : V} (height : Ordinal V)
    (bounded : C ⊆ cumulativeLevel height.val)
    (bad : ∃ x ∈ C, CarrierBad C maps (⟨(0 : V), x⟩ₖ : V)) :
    ∃ level, LeastBadLevel C maps level := by
  letI := (hasBadLevel_defines (V := V)).to_definable
  have defined : ℒₛₑₜ-predicate[V] (HasBadLevel C maps) :=
    DefinableRel₃.comp (P := HasBadLevel) (DefinableFunction.const C) (DefinableFunction.const maps)
      (DefinableFunction.projection 0)
  obtain ⟨a, ha, point⟩ := bad
  obtain ⟨level, atLevel, minimal⟩ :=
    exists_minimal (HasBadLevel C maps) defined ⟨height, a, ha, bounded a ha, point⟩
  refine ⟨level.val, level.ordinal, atLevel, fun u hu h => ?_⟩
  let α := (IsOrdinal.of_mem hu).toOrdinal
  exact not_lt_of_ge (minimal α h) (show α < level from hu)

theorem LeastBadLevel.no_bad_member {C maps level x y : V} (least : LeastBadLevel C maps level)
    (xIn : x ∈ cumulativeLevel level) (yIn : y ∈ C) (member : y ∈ x) :
    ¬ CarrierBad C maps (⟨(0 : V), y⟩ₖ : V) := by
  intro bad
  obtain ⟨u, earlier, included⟩ := (mem_cumulativeLevel least.1.toOrdinal).mp xIn
  exact least.2.2 u earlier ⟨y, yIn, included y member, bad⟩

/-- The least bad level moves with the elementary embedding that
sends the canonical diagram to its tail. -/
theorem least_bad_level_moves {lower C seed maps tail level : V} {j : V → V}
    (elementary : Elementary E j) (fixedLower : j lower = lower) (fixedCarrier : j C = C)
    (seedImage : j seed = carrierLift lower seed seed)
    (canonical : CanonicalCarrierDiagram lower C seed maps)
    (canonicalTail : CanonicalCarrierDiagram lower C (carrierLift lower seed seed) tail)
    (least : LeastBadLevel C maps level) : LeastBadLevel C tail (j level) := by
  have moved := (SetTheoryMap.relation elementary canonicalCarrierDiagram_defines ![lower, C, seed, maps]).mp canonical
  change CanonicalCarrierDiagram (j lower) (j C) (j seed) (j maps) at moved
  rw [fixedLower, fixedCarrier, seedImage] at moved
  have diagram : j maps = tail := canonical_carrier_diagram_unique moved canonicalTail
  have levelMoves := (SetTheoryMap.relation elementary leastBadLevel_defines ![C, maps, level]).mp least
  change LeastBadLevel (j C) (j maps) (j level) at levelMoves
  rwa [fixedCarrier, diagram] at levelMoves

end PalomarI0469.I0Witness
