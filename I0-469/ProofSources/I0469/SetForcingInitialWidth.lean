module
public import I0469.ChoiceForcingLength
public import I0469.ChoiceForcingSmallDomains
public import I0469.I0InverseReflectionClock
public import I0469.ChoiceForcingCritical

public section
namespace PalomarI0469.SetForcing.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open SetTheoryClosure OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem choice_def : ℒₛₑₜ-predicate[V] HistoryChoice via OrdinalChoice.formula := by
  refine .mk fun v => ?_
  have eq : v = ![v 0] := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
  exact (Iff.of_eq (congrArg (fun w => OrdinalChoice.formula.Evalb w) eq)).trans (formula_eval (v 0))

/-- The least ordinal where history-dependent choice fails is regular:
a shorter cofinal sequence and choice at all shorter lengths would
construct a branch at that ordinal as well. -/
theorem least_failure_regular (δ : Ordinal V) (bad : ¬HistoryChoice δ.val)
    (short : ∀ α : Ordinal V, α < δ → HistoryChoice α.val) : RegularLength δ.val := by
  classical
  intro α ha s fn
  by_contra unbounded
  let a := (δ.ordinal.of_mem ha).toOrdinal
  have cofinal (i : V) (hi : i ∈ δ.val) : ∃ j ∈ a.val, i ⊆ value s j := by
    by_contra no
    apply unbounded ⟨i,hi,?_⟩
    intro z hz
    obtain ⟨j,edge⟩ := mem_range_iff.mp hz
    obtain ⟨hj,inside⟩ := mem_of_mem_functions fn edge
    letI := IsFunction.of_mem fn
    rcases lt_or_ge (δ.ordinal.of_mem inside).toOrdinal (δ.ordinal.of_mem hi).toOrdinal with before | le
    · exact before
    · exact False.elim (no ⟨j,hj,(value_of_entry edge).symm ▸ (show i ⊆ z from le)⟩)
  exact bad (fun Y => choice_at_cofinal_height a δ fn cofinal (short a ha) (fun β hb => short β hb Y))

/-- Initial width for Woodin’s iteration whenever a width is needed.
The ordinary DC of the source places the first failure strictly above ω. -/
theorem initial_width (dc : InternalChoice.PointedDC V) (height : Ordinal V) :
    HistoryChoice height.val ∨ ∃ γ : Ordinal V, γ ≤ height ∧ Ordinal.ω < γ ∧ RegularLength γ.val ∧
      ¬HistoryChoice γ.val ∧ ∀ α : Ordinal V, α < γ → HistoryChoice α.val := by
  classical
  by_cases ok : HistoryChoice height.val
  · exact .inl ok
  · obtain ⟨γ,bad,least⟩ := exists_minimal (fun a : V => ¬HistoryChoice a) (choice_def (V := V)).to_definable.not ⟨height,ok⟩
    have short (α : Ordinal V) (ha : α < γ) : HistoryChoice α.val := Classical.byContradiction
      (fun h => not_lt_of_ge (least α h) ha)
    have large : Ordinal.ω < γ := lt_of_not_ge (fun small => bad ((InverseReflection.omega_history_choice dc).mono small))
    exact .inr ⟨γ,least height ok,large,least_failure_regular γ bad short,bad,short⟩

/-- At the critical supremum the first failure is strictly below the
height. If every shorter choice principle holds, the critical sequence
itself gives choice up to the height and the first forcing is unnecessary. -/
theorem initial_width_below_critical_supremum (dc : InternalChoice.PointedDC V) {height : Ordinal V}
    {κ code s : V} (orbit : I0Witness.CriticalOrbit height.val κ code s) (sup : ⋃ˢ range s = height.val) :
    HistoryChoice height.val ∨ ∃ γ : Ordinal V, γ < height ∧ Ordinal.ω < γ ∧ RegularLength γ.val ∧
      ¬HistoryChoice γ.val ∧ ∀ α : Ordinal V, α < γ → HistoryChoice α.val := by
  rcases initial_width dc height with ready | ⟨γ,le,large,reg,bad,short⟩
  · exact .inl ready
  · rcases eq_or_lt_of_le le with rfl | lt
    · have seq : Seq s := ⟨IsFunction.of_mem orbit.indexed,ω,domain_eq_of_mem_function orbit.indexed,inferInstance⟩
      have len := seq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)
      apply False.elim (bad (orbit.history_choice sup dc ?_))
      intro n hn
      have before := (mem_of_mem_functions orbit.indexed (seq.znth (len.symm ▸ hn))).2
      exact short (γ.ordinal.of_mem before).toOrdinal before
    · exact .inr ⟨γ,lt,large,reg,bad,short⟩

end PalomarI0469.SetForcing.Iteration
