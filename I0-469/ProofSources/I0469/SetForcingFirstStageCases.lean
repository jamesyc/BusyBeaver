module
public import I0469.SetForcingWitnessGround
public import I0469.ChoiceForcingRankShortChoice

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible cumulativeLevel)
open RankStage RelativeHierarchy I0Witness RankGround RankForcing OrdinalChoice
attribute [local instance] I0Witness.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

private def rankPointsEquiv {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (h : Ordinal (ConstructiblePoint X)) (γ : Ordinal V)
    (same : (cumulativeLevel h.val).val = cumulativeLevel γ.val) : Points h ≃ Points γ where
  toFun p := ⟨p.val.val,same ▸ p.property⟩
  invFun p :=
    let inside : p.val ∈ (cumulativeLevel h.val).val := same.symm ▸ p.property
    ⟨⟨p.val,class_mem (cumulativeLevel h.val).property inside⟩,inside⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem levels_injective (a b : Ordinal V) (eq : cumulativeLevel a.val = cumulativeLevel b.val) : a = b := by
  rcases lt_trichotomy a b with low | same | high
  · exact (mem_irrefl _ ((congrArg (fun T : V => T ∈ cumulativeLevel b.val) eq).mp
      (RankStatement.level_in_level b low))).elim
  · exact same
  · exact (mem_irrefl _ ((congrArg (fun T : V => T ∈ cumulativeLevel a.val) eq.symm).mp
      (RankStatement.level_in_level a high))).elim

/-- The normalized rank either already supplies bounded carrier choice,
or has an ordinal failure for the verified initial-width construction. -/
theorem _root_.PalomarI0469.I0Witness.Witness.first_stage_cases {height κ W X U graph s k : V}
    (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    (trace : InverseReflection.OrbitTrace height X U κ s)
    (d : DiagonalGround X k) :
    letI := class_zf X
    letI := class_zf (extensionBase X k)
    let A := ConstructiblePoint X
    let H : A := ⟨height,class_ordinal X w.heightOrdinal.toOrdinal⟩
    let h := ((class_ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    ∃ ne : Nonempty (Points h), letI := ne
    ∃ zf : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf
      (∃ θ : Ordinal (Points h), ¬HistoryChoice θ.val) ∨
      ∃ (M : Type) (_ : Nonempty M) (structureM : SetStructure M), letI := structureM
        M↓[ℒₛₑₜ] ⊧* I0Theory.zfcI0 ∧ ∀ φ : ArithmeticSentence,
          (ExtendedPoint X k)↓[ℒₛₑₜ] ⊧ ZF207.OmegaInterpretation.arithmeticTranslation.translate φ ↔
          M↓[ℒₛₑₜ] ⊧ ZF207.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI := class_zf X
  letI := class_zf (extensionBase X k)
  let A := ConstructiblePoint X
  let B := ExtendedPoint X k
  let H : A := ⟨height,class_ordinal X w.heightOrdinal.toOrdinal⟩
  let h := ((class_ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  let γ := w.heightOrdinal.toOrdinal
  obtain ⟨_,_,orbit⟩ := InverseReflection.class_orbit_of_trace w trace
  have elem : I0451.Identity.Elementary (· ∈ ·) w.classMap := w.classMap_elementary
  let c := orbit.criticalOrdinal.toOrdinal
  have infinite : Ordinal.ω (V := A) < c := omega_below_critical elem c orbit.rises orbit.fixed
  letI : Nonempty (Points c) := rank_nonempty c infinite
  letI : Nonempty (Points h) := rank_nonempty h (infinite.trans orbit.below)
  letI : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    limit_rank_zf elem h c orbit.below orbit.fixed orbit.fixedHeight orbit.first orbit.shift orbit.stages orbit.cofinal orbit.rises
  refine ⟨inferInstance,inferInstance,?_⟩
  classical
  by_cases fail : ∃ θ : Ordinal (Points h), ¬HistoryChoice θ.val
  · exact .inl fail
  apply Or.inr
  obtain ⟨b,bLevel,target⟩ := d.target_if_rank_has_choice
  let C : B := ⟨X,extension_has_base X k⟩
  let γB : Ordinal B := ((class_ordinal_iff (⟨γ,class_ordinal (extensionBase X k) γ⟩ : B)).mpr γ.ordinal).toOrdinal
  have presentA : RelativeConstructible X (cumulativeLevel γ.succ.val) := w.carrier ▸ base_in_class X
  have presentB : RelativeConstructible (extensionBase X k) (cumulativeLevel γ.succ.val) :=
    w.carrier ▸ extension_has_base X k
  have levelsA : (cumulativeLevel h.val).val = cumulativeLevel γ.val :=
    TransitiveClass.cumulativeLevel_val γ.succ presentA (class_ordinal X) γ γ.lt_succ.le
  have levelsB : (cumulativeLevel γB.val).val = cumulativeLevel γ.val :=
    TransitiveClass.cumulativeLevel_val γ.succ presentB (class_ordinal (extensionBase X k)) γ γ.lt_succ.le
  have next : γB.succ.val = (⟨γ.succ,class_ordinal (extensionBase X k) γ.succ⟩ : B) :=
    Subtype.ext (TransitiveClass.succ_val γB.val)
  have rankB : cumulativeLevel γB.succ.val = C := by
    apply Subtype.ext
    rw [next]
    exact (TransitiveClass.cumulativeLevel_val γ.succ presentB (class_ordinal (extensionBase X k)) γ.succ le_rfl).trans w.carrier.symm
  have same : b = γB := by
    have eq := levels_injective b.succ γB.succ (bLevel.trans rankB.symm)
    have succLe {x y : Ordinal B} (lt : x < y) : x.succ ≤ y := fun t ht => by
      rcases mem_succ_iff.mp ht with rfl | early
      · exact lt
      · exact y.ordinal.toIsTransitive.transitive _ lt _ early
    rcases lt_trichotomy b γB with low | same | high
    · exact (ne_of_lt (lt_of_le_of_lt (succLe low) γB.lt_succ) eq).elim
    · exact same
    · exact (ne_of_lt (lt_of_le_of_lt (succLe high) b.lt_succ) eq.symm).elim
  apply target
  rw [same]
  let E := (rankPointsEquiv h γ levelsA).trans (rankPointsEquiv γB γ levelsB).symm
  have edges (x y : Points h) : x ∈ y ↔ E x ∈ E y := Iff.rfl
  letI : Nonempty (Points γB) := ⟨E (Classical.choice inferInstance)⟩
  letI : (Points γB)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_membership_equiv E edges
  let P (x : B) := x ∈ cumulativeLevel γB.val
  letI : TransitiveClass P := ⟨fun {_ _} hx hy => (level_transitive γB).transitive _ hx _ hy,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γB))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γB)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  intro α δ ha hd
  let a : Points γB := ⟨α.val,ordinal_subset_level γB _ ha⟩
  let ia := ((class_ordinal_iff (P := P) a).mpr α.ordinal).toOrdinal
  let x := E.symm a
  have xOrd : IsOrdinal x := by
    have eq : E ∘ ![x] = ![a] := by funext i; exact Fin.cases (E.apply_symm_apply a) (fun j => j.elim0) i
    have test := equiv_realize E edges IsOrdinal.dfn ![x]
    rw [eq] at test
    exact (IsOrdinal.defined.iff ![x]).mp (test.mpr ((IsOrdinal.defined.iff ![a]).mpr ia.ordinal))
  have old : HistoryChoice x := Classical.byContradiction (fun no => fail ⟨xOrd.toOrdinal,no⟩)
  have choice : HistoryChoice a := E.apply_symm_apply a ▸ (history_choice_equiv E edges x).mp old
  have closedB : RankStatement.SuccClosed γB := by
    intro t ht
    have base := (class_ordinal_iff t.val).mp t.ordinal
    change (succ t.val).val ∈ γ.val
    rw [TransitiveClass.succ_val]
    exact closed base.toOrdinal ht
  exact rank_history_choice_on γB closedB ia
    ⟨_,RankGround.power_small γB closedB ⟨_,RankStatement.level_in_level γB hd⟩⟩ choice

end PalomarI0469.SetForcing
