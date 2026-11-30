module
public import I0469.I0CarrierMinimalBad

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

@[expose] def CarrierTailHistory (history : V) : Prop :=
  ∀ n ∈ (ω : V), ∀ i ∈ (ω : V),
    znth (znth history (SetTheory.succ n)) i = znth (znth history n) (SetTheory.succ i)

private theorem tailHistory_definable : ℒₛₑₜ-predicate[V] (CarrierTailHistory : V → Prop) := by
  unfold CarrierTailHistory
  definability

theorem carrier_tail_history_exists (lower C seeds : V)
    (evolves : ∀ n ∈ (ω : V), znth seeds (SetTheory.succ n) = carrierLift lower (znth seeds n) (znth seeds n)) :
    ∃ history, CarrierTailHistory history ∧
      ∀ n ∈ (ω : V), CanonicalCarrierDiagram lower C (znth seeds n) (znth history n) := by
  let R (n maps : V) := CanonicalCarrierDiagram lower C (znth seeds n) maps
  have defined : ℒₛₑₜ-relation[V] R := by
    letI := (canonicalCarrierDiagram_defines (V := V)).to_definable
    unfold R
    definability
  have total (n : V) (_ : n ∈ (ω : V)) : ∃! maps, R n maps := by
    obtain ⟨maps, present⟩ := canonical_carrier_diagram_exists lower C (znth seeds n)
    exact ⟨maps, present, fun _ other => canonical_carrier_diagram_unique other present⟩
  obtain ⟨pool, contains⟩ := replacement_rel_exists_of_mem_existsUnique (ω : V) R total defined
  obtain ⟨h, function, reads⟩ := SetTheoryClosure.relation_graph_exists (ω : V) pool R defined total
    (fun n hn maps hm => (contains maps).mpr ⟨n, hn, hm⟩)
  have domain := domain_eq_of_mem_function function
  have seq : Seq h := ⟨IsFunction.of_mem function, ω, domain, inferInstance⟩
  have length := seq.lh_eq_of domain
  have atTime (n : V) (hn : n ∈ (ω : V)) : R n (znth h n) :=
    (reads n hn _).mp (seq.znth (length.symm ▸ hn))
  refine ⟨h, ?_, atTime⟩
  intro n hn i hi
  have tail := atTime (SetTheory.succ n) (ω_succ_closed hn)
  change CanonicalCarrierDiagram lower C (znth seeds (SetTheory.succ n)) (znth h (SetTheory.succ n)) at tail
  rw [evolves n hn] at tail
  exact canonical_carrier_diagram_tail (atTime n hn) tail i hi

private theorem tailHistory_shift (h : V) (history : CarrierTailHistory h) :
    ∃ tail, CarrierTailHistory tail ∧ ∀ n ∈ (ω : V), znth tail n = znth h (SetTheory.succ n) := by
  let f (n : V) := znth h (SetTheory.succ n)
  have defined : ℒₛₑₜ-function₁[V] f := by unfold f; definability
  obtain ⟨tail, _, _, reads⟩ := sequence_of_natural_function f defined
  refine ⟨tail, ?_, reads⟩
  intro n hn i hi
  rw [reads n hn, reads _ (ω_succ_closed hn)]
  exact history _ (ω_succ_closed hn) i hi

/-- An internal shift induction identifies each original carrier map
with the head of its tail, and reads badness at that time at the
front of the corresponding tail. No arithmetic on times is needed. -/
theorem carrier_tail_facts (C : V) :
    ∀ n ∈ (ω : V), ∀ h : V, CarrierTailHistory h →
      znth (znth h 0) n = znth (znth h n) 0 ∧
      ((∀ t ∈ (ω : V), CarrierSystem C (znth h t)) →
        ∀ a ∈ C, CarrierBad C (znth h n) (⟨(0 : V), a⟩ₖ : V) ↔
          CarrierBad C (znth h 0) (⟨n, a⟩ₖ : V)) := by
  let P (n : V) := ∀ h : V, CarrierTailHistory h →
    znth (znth h 0) n = znth (znth h n) 0 ∧
      ((∀ t ∈ (ω : V), CarrierSystem C (znth h t)) →
        ∀ a ∈ C, CarrierBad C (znth h n) (⟨(0 : V), a⟩ₖ : V) ↔
          CarrierBad C (znth h 0) (⟨n, a⟩ₖ : V))
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := tailHistory_definable (V := V)
    letI := carrierSystem_definable C
    letI := carrierBad_definable C
    unfold P
    definability
  apply naturalNumber_induction P defined
  · exact fun _ _ => ⟨rfl, fun _ _ _ => Iff.rfl⟩
  · intro n hn previous h history
    obtain ⟨tail, tailHistory, shift⟩ := tailHistory_shift h history
    have known := previous tail tailHistory
    have head := known.1
    rw [shift 0 zero_mem_ω, shift n hn] at head
    refine ⟨(history 0 zero_mem_ω n hn).symm.trans head, ?_⟩
    intro systems a ha
    have tailSystems (i : V) (hi : i ∈ (ω : V)) : CarrierSystem C (znth tail i) := by
      rw [shift i hi]
      exact systems _ (ω_succ_closed hi)
    have before := known.2 tailSystems a ha
    rw [shift 0 zero_mem_ω, shift n hn] at before
    have shifted := (systems 0 zero_mem_ω).tail_bad_iff
      (history 0 zero_mem_ω) (mem_prod_iff.mpr ⟨n, hn, a, ha, rfl⟩)
    exact before.trans (by simpa only [shiftCarrierPair, kpair.π₁_kpair, kpair.π₂_kpair] using shifted)

theorem carrier_tail_systems {C h : V} (history : CarrierTailHistory h) (first : CarrierSystem C (znth h 0)) :
    ∀ n ∈ (ω : V), CarrierSystem C (znth h n) := by
  let P (n : V) := CarrierSystem C (znth h n)
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := carrierSystem_definable C
    unfold P
    definability
  apply naturalNumber_induction P defined
  · exact first
  · intro n hn prior
    refine ⟨fun i hi => ?_, fun i hi a ha b hb => ?_⟩
    · rw [history n hn i hi]
      exact prior.function _ (ω_succ_closed hi)
    · rw [history n hn i hi]
      exact prior.compares _ (ω_succ_closed hi) a ha b hb

/-- A descending family would have a bad carrier value of least
level at some time. Its image stays at the least bad level, so a bad
predecessor at any common later time contradicts minimality. -/
theorem carrier_limit_well_founded {C history : V} (shifts : CarrierTailHistory history)
    (first : CarrierSystem C (znth history 0)) (height : Ordinal V) (bounded : C ⊆ cumulativeLevel height.val)
    (advance : ∀ n ∈ (ω : V), ∀ a, LeastBadLevel C (znth history n) a →
      ∃ b, LeastBadLevel C (znth history (SetTheory.succ n)) b ∧
        ∀ x ∈ C, x ∈ cumulativeLevel a →
          value (znth (znth history n) 0) x ∈ cumulativeLevel b) :
    CollapseRecursion.InternallyWellFounded (carrierLimitNodes C (znth history 0))
      (CarrierCompare E C (znth history 0)) := by
  have systems := carrier_tail_systems shifts first
  have noBad (p : V) (hp : p ∈ CarrierPairs C) : ¬ CarrierBad C (znth history 0) p := by
    intro bad
    obtain ⟨n, hn, a, ha, rfl⟩ := mem_prod_iff.mp hp
    have compare := (carrier_tail_facts C n hn history shifts).2 systems
    have atZero := (compare a ha).mpr bad
    obtain ⟨level, least⟩ := least_bad_level_exists height bounded ⟨a, ha, atZero⟩
    obtain ⟨x, hx, xLevel, xBad⟩ := least.2.1
    let p : V := ⟨n, x⟩ₖ
    have pBad : CarrierBad C (znth history 0) p := (compare x hx).mp xBad
    obtain ⟨A, aSub, atP, down⟩ := pBad
    obtain ⟨q, hq, below⟩ := down p atP
    have qBad : CarrierBad C (znth history 0) q := ⟨A, aSub, hq, down⟩
    obtain ⟨m, hm, qTime, nTime, g, f, left, right, member⟩ := below
    have fRun : CarrierRun C (znth history 0) n x f := by
      simpa only [p, kpair.π₁_kpair, kpair.π₂_kpair] using right
    have nm : n ⊆ m := by simpa only [p, kpair.π₁_kpair] using nTime
    let y := znth g m
    have yIn : y ∈ C := left.value_mem hm
    let yPair : V := ⟨m, y⟩ₖ
    have yPairIn : yPair ∈ CarrierPairs C := mem_prod_iff.mpr ⟨m, hm, y, yIn, rfl⟩
    obtain ⟨r, rRun⟩ := first.run yPairIn
    have yTime : kpair.π₁ yPair ⊆ m := by simp [yPair]
    have yRead : znth r m = y := by
      simpa only [yPair, kpair.π₁_kpair, kpair.π₂_kpair] using rRun.at_start (time_in_pairs yPairIn)
    have agrees : CarrierCompare Eq C (znth history 0) q yPair :=
      ⟨m, hm, qTime, yTime, g, r, left, rRun, yRead.symm⟩
    have yBad := first.bad_of_agrees yPairIn agrees qBad
    have laterBad := ((carrier_tail_facts C m hm history shifts).2 systems y yIn).mpr yBad
    let P (i : V) := n ⊆ i →
      ∃ a, LeastBadLevel C (znth history i) a ∧ znth f i ∈ cumulativeLevel a
    have Pdef : ℒₛₑₜ-predicate[V] P := by
      letI := (leastBadLevel_defines (V := V)).to_definable
      letI := (I0451.Logic.ZFModel.cumulativeLevel_defines (V := V)).to_definable
      unfold P
      definability
    have starts (i : V) (same : i = n) :
        ∃ a, LeastBadLevel C (znth history i) a ∧ znth f i ∈ cumulativeLevel a := by
      subst i
      exact ⟨level, least, (fRun.at_start hn).symm ▸ xLevel⟩
    have follows : ∀ i ∈ (ω : V), P i := by
      apply naturalNumber_induction P Pdef
      · intro sub
        have same : n = (0 : V) := subset_antisymm sub (by simp [zero_def])
        exact starts 0 same.symm
      · intro i hi previous sub
        rcases natural_below_successor hn hi sub with same | earlier
        · exact starts _ same.symm
        · obtain ⟨a, least', inLevel⟩ := previous earlier
          obtain ⟨b, moved, stays⟩ := advance i hi a least'
          refine ⟨b, moved, ?_⟩
          rw [fRun.after i hi earlier, (carrier_tail_facts C i hi history shifts).1]
          exact stays _ (fRun.value_mem hi) inLevel
    obtain ⟨later, leastLater, earlierValue⟩ := follows m hm nm
    exact leastLater.no_bad_member earlierValue yIn member laterBad
  intro A boundedA inhabited
  by_contra missing
  have descends (x : V) (hx : x ∈ A) : ∃ y ∈ A, CarrierCompare E C (znth history 0) y x := by
    by_contra none
    exact missing ⟨x, hx, fun y hy edge => none ⟨y, hy, edge⟩⟩
  obtain ⟨p, hp⟩ := inhabited.nonempty
  have allPairs : A ⊆ CarrierPairs C := subset_trans boundedA (carrierLimitNodes_subset _ _)
  exact noBad p (allPairs p hp) ⟨A, allPairs, hp, descends⟩

end PalomarI0469.I0Witness
