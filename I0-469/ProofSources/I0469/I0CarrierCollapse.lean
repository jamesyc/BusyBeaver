module
public import I0469.I0CarrierLimitWellFounded
public import I0469.I0CarrierLimitDiagram
public import I0469.ClassRankAbsoluteness

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (at_iff_mem_kpair)
open I0451.Logic.ZFModel (RelativeConstructible cumulativeLevel cumulativeLevel_defines)
open RelativeHierarchy
open CollapseRecursion (MostowskiCollapse mostowski_collapse InternallyWellFounded)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

/-- The direct limit of the actual carrier restrictions has a
transitive collapse inside the constructible model. -/
theorem Witness.constructible_carrier_collapse {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := carrierPoint X
    ∃ maps values collapse : Point, CarrierSystem C maps ∧
      (∀ n ∈ (ω : Point), Restricts X (kpair.π₁ (znth history n.val)) X X (znth maps n).val) ∧
      MostowskiCollapse (carrierLimitNodes C maps) (CarrierCompare (fun a b : Point => a ∈ b) C maps)
        values collapse := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := carrierPoint X
  let lower := ⋃ˢ C
  let seed : Point := ⟨graph, w.proper⟩
  let γ := w.heightOrdinal.toOrdinal
  let index : Point := ⟨γ.succ, class_ordinal X γ.succ⟩
  let bound := ((class_ordinal_iff index).mpr γ.succ.ordinal).toOrdinal
  have rankIn : RelativeConstructible X (cumulativeLevel (γ.succ : V)) :=
    Eq.mp (congrArg (RelativeConstructible X) w.carrier) C.property
  have bounded : C ⊆ cumulativeLevel bound.val := by
    apply (class_subset_iff C (cumulativeLevel bound.val)).mpr
    have named := TransitiveClass.cumulativeLevel_val γ.succ rankIn (class_ordinal X) γ.succ le_rfl
    change (cumulativeLevel bound.val).val = cumulativeLevel (γ.succ : V) at named
    rw [named]
    have carrier : C.val = cumulativeLevel (γ.succ : V) := w.carrier
    rw [carrier]
  obtain ⟨maps, canonical, system, restrictions⟩ := w.constructible_carrier_diagram closed start each
  obtain ⟨seeds, _, _, begins, seedData⟩ := w.constructible_seed_history closed start each
  obtain ⟨tails, shifts, tailData⟩ := carrier_tail_history_exists lower C seeds (fun n hn => (seedData n hn).2)
  have first : znth tails 0 = maps := by
    have present := tailData 0 zero_mem_ω
    rw [begins] at present
    exact canonical_carrier_diagram_unique present canonical
  have firstSystem : CarrierSystem C (znth tails 0) := by rw [first]; exact system
  have advance (n : Point) (hn : n ∈ (ω : Point)) (level : Point)
      (least : LeastBadLevel C (znth tails n) level) :
      ∃ result, LeastBadLevel C (znth tails (SetTheory.succ n)) result ∧
        ∀ x ∈ C, x ∈ cumulativeLevel level → value (znth (znth tails n) 0) x ∈ cumulativeLevel result := by
    have rawTime : n.val ∈ (ω : V) :=
      class_omega_val (X := X) ▸ (show n.val ∈ (ω : Point).val from hn)
    obtain ⟨_, _, state⟩ := (each n.val rawTime).1
    have stateClosed : RankStatement.SuccClosed state.heightOrdinal.toOrdinal :=
      (show state.heightOrdinal.toOrdinal = w.heightOrdinal.toOrdinal from Ordinal.ext rfl).symm ▸ closed
    let p : Point := ⟨kpair.π₂ (znth history n.val), state.proper⟩
    have seedName : znth seeds n = p := Subtype.ext (seedData n hn).1
    have pIn : p ∈ C := by
      change p.val ∈ X
      exact state.seed_mem_carrier stateClosed
    have atSeed : state.classMap p = carrierLift lower p p := state.carrier_lift_value stateClosed p pIn
    have here := tailData n hn
    rw [seedName] at here
    have later := tailData (SetTheory.succ n) (ω_succ_closed hn)
    have seedMove := (seedData n hn).2
    rw [seedName] at seedMove
    rw [seedMove] at later
    have leastMoves := least_bad_level_moves state.classMap_elementary state.classMap_lower
      state.classMap_carrier atSeed here later least
    refine ⟨state.classMap level, leastMoves, fun x hx located => ?_⟩
    have head := (carrier_tail_facts C n hn tails shifts).1
    rw [first] at head
    let g := znth maps n
    have internal : g ∈ C ^ C := (class_function_iff g C C).mpr (restrictions n hn).1
    letI := IsFunction.of_mem internal
    have rawEdge : At E g.val x.val (state.classMap x).val :=
      ((restrictions n hn).2 x.val hx _).mpr (state.classMap_at x)
    have point := SetTheoryClosure.value_of_entry
      ((at_iff_mem_kpair _ _ _).mp ((class_at_iff g x (state.classMap x)).mpr rawEdge))
    have membership := state.classMap_elementary (.mem 0 1 : I0451.Identity.Formula 2)
      (![x, cumulativeLevel level] : Fin 2 → Point)
    change (x ∈ cumulativeLevel level) ↔ state.classMap x ∈ state.classMap (cumulativeLevel level) at membership
    have levelMoves := SetTheoryMap.preservesFunction state.classMap_elementary cumulativeLevel_defines ![level]
    change state.classMap (cumulativeLevel level) = cumulativeLevel (state.classMap level) at levelMoves
    rw [← head]
    change value g x ∈ cumulativeLevel (state.classMap level)
    rw [point, ← levelMoves]
    exact membership.mp located
  have wf := carrier_limit_well_founded shifts firstSystem bound bounded advance
  rw [first] at wf
  have transitive : IsTransitive C := (TransitiveClass.transitive_iff C).mpr
    (show IsTransitive X from w.carrier.symm ▸ RankStage.level_transitive γ.succ)
  obtain ⟨values, collapse, collapses⟩ := mostowski_collapse _ _
    (carrierCompare_definable C maps (fun a b : Point => a ∈ b) (by definability)) wf
    (carrierLimit_extensional system transitive)
  exact ⟨maps, values, collapse, system, restrictions, collapses⟩

end PalomarI0469.I0Witness
