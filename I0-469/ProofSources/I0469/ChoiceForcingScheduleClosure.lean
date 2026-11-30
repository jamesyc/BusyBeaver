module
public import I0469.ChoiceForcingRankGroundElementary
public import I0469.ChoiceForcingReflectingCardinals
public import I0469.SetForcingWoodinSchedule

public section
namespace PalomarI0469.SetForcing.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_defines domainMem)
open I0451.Identity (Elementary Formula)
open RankGround RankStage I0Witness MembershipFormula
attribute [local instance] I0Witness.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed ordinal below the orbit supremum is below the critical
point. This puts an invariant choice of starting width in Vκ. -/
theorem fixed_ordinal_below_critical (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (o : ClassOrbit height.val κ s j)
    (a : Ordinal V) (low : a < height) (fixed : j a.val = a.val) : a.val ∈ κ := by
  by_contra no
  have ka : o.criticalOrdinal.toOrdinal ≤ a := le_of_not_gt no
  have all : ∀ n ∈ (ω : V), znth s n ⊆ a.val := by
    apply naturalNumber_induction (fun n => znth s n ⊆ a.val) (by definability)
    · exact o.first.symm ▸ ka
    · intro n hn ih
      have moved : j (znth s n) ⊆ j a.val := (SetTheoryMap.relation elem Subset.defined_isSubsetOf ![znth s n,a.val]).mp ih
      rwa [fixed,o.shift n hn] at moved
  obtain ⟨n,hn,late⟩ := o.cofinal a.val low
  exact mem_irrefl a.val (all n hn _ late)

/-- A first failure of DC computed in Vλ already lies below the
critical point, since the formula asserting a failure has a small
witness in the same rank structure. -/
theorem initial_width_below_critical (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (o : ClassOrbit height.val κ s j)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (γ : Ordinal (Points height)) (bad : ¬OrdinalChoice.HistoryChoice γ.val)
    (short : ∀ β : Ordinal (Points height), β < γ → OrdinalChoice.HistoryChoice β.val) :
    γ.val.val ∈ cumulativeLevel κ := by
  let D := cumulativeLevel height.val
  let φ : SetTheorySemisentence 1 := “g. !IsOrdinal.dfn g ∧ ¬!OrdinalChoice.formula g”
  let body := lower φ id Empty.elim
  have read (g : Points height) : evalIn D body ![g.val] ↔ IsOrdinal g ∧ ¬OrdinalChoice.HistoryChoice g := by
    have vals : Subtype.val ∘ ![g] = ![g.val] := by funext k; exact Fin.cases rfl (fun t => t.elim0) k
    rw [← vals,evalIn_points]
    have low : body.eval (domainMem D) ![g] ↔ φ.Evalb ![g] := by
      simpa only [body,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,I0Witness.stage_mem] using lower_eval φ id Empty.elim ![g]
    apply low.trans
    have choice : Defined (fun v : Fin 1 → Points height => OrdinalChoice.HistoryChoice (v 0)) OrdinalChoice.formula := by
      refine .mk fun v => ?_
      rw [Matrix.fun_eq_vec_one v]
      exact OrdinalChoice.formula_eval _
    simp [φ,IsOrdinal.defined.iff,choice.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  let K := o.criticalOrdinal.toOrdinal
  obtain ⟨b,hb,found⟩ := small_witness elem height K o.below o.fixed o.fixedHeight o.first o.shift o.stages o.cofinal body
    (![] : Fin 0 → V) (fun i => i.elim0) ⟨γ.val.val,γ.val.property,(read γ.val).mpr ⟨γ.ordinal,bad⟩⟩
  let t : Points height := ⟨b,I0451.Logic.ZFModel.cumulativeLevel_mono (show K ≤ height from le_of_lt o.below) _ hb⟩
  have failed := (read t).mp found
  have le : γ ≤ failed.1.toOrdinal := le_of_not_gt fun small => failed.2 (short failed.1.toOrdinal small)
  rcases eq_or_lt_of_le le with eq | lt
  · exact (congrArg (fun z : Ordinal (Points height) => z.val.val ∈ cumulativeLevel κ) eq).mpr hb
  · exact (level_transitive K).transitive b hb γ.val.val lt

def rowFormula : Formula 3 := lower scheduleRowDef id Empty.elim

private def ClosedRows (D seed k B : V) : Prop :=
  ∀ i ∈ k, ∀ row ∈ D, evalIn D rowFormula ![row,i,seed] → row ∈ B

private def closedRowsDef : SetTheorySemisentence 4 :=
  let row := toFormula rowFormula.restrictTo
  “D seed k B. ∀ i ∈ k, ∀ r ∈ D, !row r i seed D → r ∈ B”

private theorem closedRows_defined : ℒₛₑₜ-relation₄[V] ClosedRows via closedRowsDef := by
  have test : Defined (fun v : Fin 4 → V => rowFormula.restrictTo.eval (· ∈ ·) v) (toFormula rowFormula.restrictTo) := .mk (toFormula_eval _)
  refine .mk fun v => ?_
  have tail (a b : V) : Fin.snoc (fun _ : Fin 1 => a) b = (a :> fun _ : Fin 1 => b) := by
    funext k
    have cases : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
    rcases cases k with rfl | rfl <;> rfl
  simp [closedRowsDef,ClosedRows,evalIn,test.iff,tail,Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def]

theorem rank_schedule_row_read (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed r i : Points height) :
    evalIn (cumulativeLevel height.val) rowFormula ![r.val,i.val,seed.val] ↔ r = scheduleRow seed i := by
  let D := cumulativeLevel height.val
  have slots : Subtype.val ∘ (![r,i,seed] : Fin 3 → Points height) = ![r.val,i.val,seed.val] := by
    rw [Matrix.fun_eq_vec_three (Subtype.val ∘ (![r,i,seed] : Fin 3 → Points height))] <;> rfl
  rw [← slots,evalIn_points]
  apply Iff.trans _ (scheduleRow_defines.iff ![r,i,seed])
  simpa only [rowFormula,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,I0Witness.stage_mem] using
    lower_eval scheduleRowDef id Empty.elim ![r,i,seed]

/-- An entire canonical schedule row computed in the rank ground belongs
to V_(κ_n) whenever its index is below κ_n. This applies to the coded
order and forcing names as well as the numerical width and cutoff. -/
theorem orbit_schedule_row_closure (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (o : ClassOrbit height.val κ s j)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Points height) (small : seed.val ∈ cumulativeLevel κ) :
    ∀ n ∈ (ω : V), ∀ i : Points height, i.val ∈ znth s n →
      (scheduleRow seed i).val ∈ cumulativeLevel (znth s n) := by
  let D := cumulativeLevel height.val
  have chooseRow := rank_schedule_row_read height seed
  have defB := (closedRows_defined (V := V)).to_definable
  have levels := I0451.Logic.ZFModel.cumulativeLevel_defined (V := V)
  have all : ∀ n ∈ (ω : V), ClosedRows D seed.val (znth s n) (cumulativeLevel (znth s n)) := by
    apply naturalNumber_induction (fun n => ClosedRows D seed.val (znth s n) (cumulativeLevel (znth s n))) (by definability)
    · rw [o.first]
      intro i hi r hr found
      let K := o.criticalOrdinal.toOrdinal
      let index : Points height := ⟨i,ordinal_subset_level height _ (height.ordinal.toIsTransitive.transitive _ o.below _ hi)⟩
      let out : Points height := ⟨r,hr⟩
      let args : Fin 2 → V := ![i,seed.val]
      have below (k : Fin 2) : args k ∈ cumulativeLevel κ := by
        rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
        · exact ordinal_subset_level K _ hi
        · exact small
      obtain ⟨v,hv,eq⟩ := small_witness elem height K o.below o.fixed o.fixedHeight o.first o.shift o.stages o.cofinal
        rowFormula args below ⟨r,hr,found⟩
      let v' : Points height := ⟨v,I0451.Logic.ZFModel.cumulativeLevel_mono (show K ≤ height from le_of_lt o.below) _ hv⟩
      have same : v' = out := ((chooseRow v' index).mp eq).trans ((chooseRow out index).mp found).symm
      exact (congrArg (fun z : V => z ∈ cumulativeLevel κ) (show v = r from congrArg Subtype.val same)).mp hv
    · intro n hn ih
      have next := (SetTheoryMap.relation elem closedRows_defined ![D,seed.val,znth s n,cumulativeLevel (znth s n)]).mp ih
      have fixedD : j D = D := (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![height.val]).trans (congrArg cumulativeLevel o.fixedHeight)
      have moved : j (cumulativeLevel (znth s n)) = cumulativeLevel (znth s (succ n)) :=
        (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![znth s n]).trans (congrArg cumulativeLevel (o.shift n hn))
      change ClosedRows (j D) (j seed.val) (j (znth s n)) (j (cumulativeLevel (znth s n))) at next
      rwa [fixedD,o.fixed _ small,o.shift n hn,moved] at next
  intro n hn i hi
  exact all n hn _ hi _ (scheduleRow seed i).property ((chooseRow _ i).mpr rfl)

end PalomarI0469.SetForcing.Iteration
