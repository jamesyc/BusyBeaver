module
public import I0469.I0InnerBadPoints
public import I0469.I0CarrierLimitTail

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open RelativeHierarchy
open I0451.Logic.ZFModel (relativeConstructibleStage)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Badness of a raw representative is read at its canonical limit point. -/
@[expose] def BadAt (X history p : V) : Prop :=
  ∃ q, AmbientLimitAt X history p q ∧ AmbientBadPoint X history q

private def ambientEdgeDef : SetTheorySemisentence 4 := ambientCompareDef (“x y. x ∈ y”)

def ambientBadPointDef : SetTheorySemisentence 3 :=
  “X history p. ∃ A, p ∈ A ∧ (∀ q ∈ A, !ambientLimitNodeDef X history q) ∧
    ∀ q ∈ A, ∃ r ∈ A, !ambientEdgeDef X history r q”

theorem ambientBadPoint_defines : ℒₛₑₜ-relation₃[V] AmbientBadPoint via ambientBadPointDef := by
  have membership : ℒₛₑₜ-relation[V] (fun x y : V => x ∈ y) via “x y. x ∈ y” := .mk fun v => by simp
  have edge : ℒₛₑₜ-relation₄[V] (AmbientCompare (fun x y : V => x ∈ y)) via ambientEdgeDef := ambientCompare_defines membership
  exact .mk fun v => by simp [ambientBadPointDef, AmbientBadPoint, ambientLimitNode_defines.iff,
    edge.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

def badAtDef : SetTheorySemisentence 3 :=
  “X history p. ∃ q, !ambientLimitAtDef X history p q ∧ !ambientBadPointDef X history q”

theorem badAt_defines : ℒₛₑₜ-relation₃[V] BadAt via badAtDef :=
  .mk fun v => by simp [badAtDef, BadAt, ambientLimitAt_defines.iff, ambientBadPoint_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

section Stage

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
include w closed clock pairs onto states

/-- A fixed transitive stage contains all predecessors of each of its
limit points. Badness can therefore be tested on its set-sized diagram. -/
theorem Witness.bad_at_iff_stage (β : Ordinal V) {maps p : V}
    (reads : ∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n))
      (relativeConstructibleStage X β.val) (relativeConstructibleStage X β.val) (znth maps n))
    (fixed : ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n))
      (relativeConstructibleStage X β.val) (relativeConstructibleStage X β.val))
    (system : CarrierSystem (relativeConstructibleStage X β.val) maps)
    (inside : p ∈ CarrierPairs (relativeConstructibleStage X β.val)) :
    BadAt X history p ↔ CarrierBad (relativeConstructibleStage X β.val) maps p := by
  let S := relativeConstructibleStage X β.val
  let B := CarrierPairs S
  have present := stage_in_class X β
  have comparison {a b : V} (ha : a ∈ B) (hb : b ∈ B) (R : V → V → Prop) :=
    w.ambient_compare_iff_stage closed clock pairs onto states β (R := R) reads ha hb
  constructor
  · rintro ⟨q, atQ, A, qA, _, desc⟩
    have qB : q ∈ B := ambient_compare_stays_in_stage (R := Eq) states present fixed
      (fun _ _ eq hit => eq.symm ▸ hit) inside (ambient_agrees_symm atQ.2)
    have bad : CarrierBad S maps q := by
      refine ⟨A ∩ B, fun _ h => (mem_inter_iff.mp h).2, mem_inter_iff.mpr ⟨qA,qB⟩, ?_⟩
      intro a ha
      obtain ⟨inA,inB⟩ := mem_inter_iff.mp ha
      obtain ⟨b,hb,edge⟩ := desc a inA
      have bB : b ∈ B := ambient_compare_stays_in_stage states present fixed
        (fun x y (mem : x ∈ y) hy => (stages_transitive X β).transitive y hy x mem) inB edge
      exact ⟨b,mem_inter_iff.mpr ⟨hb,bB⟩,(comparison bB inB _).mp edge⟩
    exact system.bad_of_agrees inside (agrees_symm ((comparison inside qB Eq).mp atQ.2)) bad
  · rintro ⟨A, sub, pA, desc⟩
    have unique (a : V) (ha : a ∈ A) := w.ambient_limit_at_unique closed clock pairs onto states
      (ambient_node_of_bounded present (sub a ha))
    have defined : ℒₛₑₜ-relation[V] (AmbientLimitAt X history) := by
      letI := (ambientLimitAt_defines (V := V)).to_definable
      exact DefinableRel₄.comp (P := AmbientLimitAt) (DefinableFunction.const X) (DefinableFunction.const history)
        (DefinableFunction.projection 0) (DefinableFunction.projection 1)
    obtain ⟨image, entries⟩ := replacement_rel_exists_of_mem_existsUnique A (AmbientLimitAt X history) unique defined
    obtain ⟨q, atQ, _⟩ := unique p pA
    refine ⟨q,atQ,image,(entries q).mpr ⟨p,pA,atQ⟩,?_,?_⟩
    · intro r hr
      obtain ⟨_,_,hit⟩ := (entries r).mp hr
      exact hit.1
    · intro r hr
      obtain ⟨a,ha,atA⟩ := (entries r).mp hr
      obtain ⟨b,hb,edge⟩ := desc a ha
      obtain ⟨z,atB,_⟩ := unique b hb
      exact ⟨z,(entries z).mpr ⟨b,hb,atB⟩,
        (w.ambient_membership_respects_agreement closed clock pairs onto states atB.2 atA.2).mp
          ((comparison (sub b hb) (sub a ha) _).mpr edge)⟩

/-- Dropping the first map preserves badness when the representative's
time coordinate is shifted by one. -/
theorem Witness.bad_at_tail {tail p : V} (shift : ∀ n ∈ (ω : V), znth tail n = znth history (SetTheory.succ n))
    (hp : AmbientNode X p) : BadAt X tail p ↔ BadAt X history (shiftCarrierPair p) := by
  have tailStates (n : V) (hn : n ∈ (ω : V)) : IterationState height W X (znth tail n) := by
    rw [shift n hn]
    exact states _ (ω_succ_closed hn)
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun a ha => (mem_singleton_iff.mp ha).symm ▸ hp)
  let S := relativeConstructibleStage X β.val
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  obtain ⟨n,hn,x,hx,shape⟩ := mem_prod_iff.mp pIn
  have shiftedIn : shiftCarrierPair p ∈ CarrierPairs S := by
    rw [shape]
    exact mem_prod_iff.mpr ⟨_,ω_succ_closed hn,x,hx,by simp [shiftCarrierPair]⟩
  obtain ⟨later, _, _, times⟩ := sequence_of_natural_function (fun i : V => znth maps (SetTheory.succ i)) (by definability)
  have tailReads (i : V) (hi : i ∈ (ω : V)) : Restricts X (kpair.π₁ (znth tail i)) S S (znth later i) := by
    rw [shift i hi, times i hi]
    exact reads _ (ω_succ_closed hi)
  have tailFixed (i : V) (hi : i ∈ (ω : V)) : MapAt X (kpair.π₁ (znth tail i)) S S := by
    rw [shift i hi]
    exact fixed _ (ω_succ_closed hi)
  have tailSystem : CarrierSystem S later := by
    constructor
    · intro i hi
      rw [times i hi]
      exact system.function _ (ω_succ_closed hi)
    · intro i hi
      rw [times i hi]
      exact system.compares _ (ω_succ_closed hi)
  exact (w.bad_at_iff_stage closed clock pairs onto tailStates β tailReads tailFixed tailSystem pIn).trans
    ((system.tail_bad_iff times pIn).trans
      (w.bad_at_iff_stage closed clock pairs onto states β reads fixed system shiftedIn).symm)

end Stage
end PalomarI0469.I0Witness
