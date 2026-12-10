module
public import Turing.SetTheory.Coding.FiniteFormulaEncoding
public import Turing.SetTheory.Coding.RelativeConstructible

@[expose] public section
namespace Turing.Theory.I0.Iteration.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel Turing.SetTheory.Coding.SetFormulaPrograms Turing.SetTheory.Coding.AssignmentCode

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem subset_defined_in_stage {S A : V} {n : Nat} (φ : Turing.FirstOrder.MembershipFragment.Formula (n + 1))
    (params : Fin n → Domain E S) (sub : A ⊆ S)
    (reads : ∀ a : Domain E S, a.val ∈ A ↔ φ.eval (domainMem S) (Fin.cases a params)) :
    A ∈ definableSubsets S := by
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, index, formula⟩ := encode_finite_formula φ ∅ empty
  obtain ⟨args, values⟩ := matching_arguments_exist params
  have argsIn : args ∈ tupleUniverse S := (mem_tupleUniverse S args).mpr
    ⟨values.tuple.1, values.tuple.2.1.symm ▸ ofNat_mem_ω n, values.tuple.2.2⟩
  have arity : nodeArity word index = SetTheory.succ (lh args) := formula.arity.trans
    ((num_succ_def n).trans (congrArg SetTheory.succ values.tuple.2.1.symm))
  refine (mem_definableSubsets A S).mpr ⟨sub, word, formula.formed, index, formula.indexMem, args, argsIn, arity, ?_⟩
  intro a ha
  exact (reads ⟨a, ha⟩).trans (formula.evaluates (values.append ⟨a, ha⟩)).symm

/-- In a transitive stage, each element defines a subset using itself as
a parameter and the membership atom. -/
theorem stage_subset_definable {S : V} (transitive : IsTransitive S) : S ⊆ definableSubsets S := by
  intro x inside
  let x' : Domain E S := ⟨x, inside⟩
  exact subset_defined_in_stage (.mem 0 1) (![x'] : Fin 1 → Domain E S) (transitive.transitive x inside) fun _ => Iff.rfl

theorem definableSubsets_transitive {S : V} (transitive : IsTransitive S) : IsTransitive (definableSubsets S) := by
  constructor
  intro a ha x hx
  exact stage_subset_definable transitive x (((mem_definableSubsets a S).mp ha).1 x hx)

theorem stage_mem_definable (S : V) : S ∈ definableSubsets S := by
  let tautology : Turing.FirstOrder.MembershipFragment.Formula 1 := (.bot : Turing.FirstOrder.MembershipFragment.Formula 1).negation
  exact subset_defined_in_stage tautology (![] : Fin 0 → Domain E S) (subset_refl S) fun a => by
    simp [tautology, Turing.FirstOrder.MembershipFragment.Formula.eval, a.property]

private theorem stage_history (base : V) (α : Ordinal V) :
    ∃ f : V, Seq f ∧ lh f = (α : V) ∧
      (∀ β ∈ (α : V), znth f β = relativeConstructibleStage base β) ∧
      relativeConstructibleStage base (α : V) = constructibleStep (TransitiveClosure.transClosure ({base} : V)) f := by
  let c := relativeConstructibleIteration (V := V)
  let seed := TransitiveClosure.transClosure ({base} : V)
  let v : Fin 1 → V := ![seed]
  obtain ⟨g, attempt, length, here⟩ := c.result_spec_of_isOrdinal v (α : V)
  have bound : (α : V) ⊆ lh g := by
    rw [length]
    exact fun x hx => mem_succ_iff.mpr (.inr hx)
  let f := g ↾ (α : V)
  have seq : Seq f := attempt.1.restrict bound
  have size : lh f = (α : V) := attempt.1.lh_restrict bound
  refine ⟨f, seq, size, ?_, ?_⟩
  · intro β earlier
    have entry := seq.znth (size.symm ▸ earlier)
    have onG := SetTheory.restrict_subset g (α : V) _ entry
    exact c.result_eq_of_mem v β attempt onG
  · exact (attempt.2 (α : V) (length.symm ▸ mem_succ_self _) _).mp here

theorem stages_transitive (base : V) (α : Ordinal V) : IsTransitive (relativeConstructibleStage base (α : V)) := by
  let P (a : V) := IsTransitive (relativeConstructibleStage base a)
  have defined : ℒₛₑₜ-predicate[V] P := by
    have stages := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous
  change IsTransitive (relativeConstructibleStage base (a : V))
  obtain ⟨f, seq, length, records, stage⟩ := stage_history base a
  rw [stage]
  unfold constructibleStep
  rw [length]
  by_cases zero : (a : V) = ∅
  · rw [if_pos zero]
    infer_instance
  rw [if_neg zero]
  by_cases next : (a : V) = SetTheory.succ (⋃ˢ (a : V))
  · rw [if_pos next]
    have inside : ⋃ˢ (a : V) ∈ (a : V) := (congrArg (fun t : V => ⋃ˢ (a : V) ∈ t) next).mpr (mem_succ_self _)
    rw [records _ inside]
    exact definableSubsets_transitive (previous (IsOrdinal.of_mem inside).toOrdinal inside)
  rw [if_neg next]
  apply IsTransitive.sUnion
  intro z h
  obtain ⟨i, entry⟩ := mem_range_iff.mp h
  have inside : i ∈ (a : V) := length ▸ seq.lt_lh_of_mem entry
  rw [← seq.znth_eq_of_mem entry, records _ inside]
  exact previous (IsOrdinal.of_mem inside).toOrdinal inside

theorem union_successor {α : V} (ordinal : IsOrdinal α) : ⋃ˢ (SetTheory.succ α) = α := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨a, earlier, hit⟩
    rcases mem_succ_iff.mp earlier with rfl | before
    · exact hit
    · exact ordinal.toIsTransitive.transitive a before z hit
  · exact fun hit => ⟨α, mem_succ_self α, hit⟩

theorem stage_successor (base : V) (α : Ordinal V) :
    relativeConstructibleStage base (α.succ : V) = definableSubsets (relativeConstructibleStage base (α : V)) := by
  obtain ⟨f, _, length, records, stage⟩ := stage_history base α.succ
  rw [stage]
  unfold constructibleStep
  have populated : SetTheory.succ (α : V) ≠ ∅ := fun eq => not_mem_empty (eq ▸ mem_succ_self (α : V))
  rw [length, Ordinal.succ_val, if_neg populated, union_successor α.ordinal, if_pos rfl]
  exact congrArg definableSubsets (records (α : V) (mem_succ_self (α : V)))

theorem mem_stage_limit (base : V) (α : Ordinal V) (nonzero : (α : V) ≠ ∅)
    (limit : (α : V) ≠ SetTheory.succ (⋃ˢ (α : V))) (z : V) :
    z ∈ relativeConstructibleStage base (α : V) ↔
      ∃ β ∈ (α : V), z ∈ relativeConstructibleStage base β := by
  obtain ⟨f, seq, length, records, stage⟩ := stage_history base α
  rw [stage, constructibleStep, length, if_neg nonzero, if_neg limit]
  constructor
  · rintro member
    obtain ⟨value, atF, inside⟩ := mem_sUnion_iff.mp member
    obtain ⟨β, pair⟩ := mem_range_iff.mp atF
    have below : β ∈ (α : V) := length ▸ seq.lt_lh_of_mem pair
    exact ⟨β, below, (records β below) ▸ (seq.znth_eq_of_mem pair).symm ▸ inside⟩
  · rintro ⟨β, below, inside⟩
    have entry := seq.znth (length.symm ▸ below)
    exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr ⟨β, entry⟩, (records β below).symm ▸ inside⟩

theorem stages_monotone (base : V) (α : Ordinal V) :
    ∀ β ∈ (α : V), relativeConstructibleStage base β ⊆ relativeConstructibleStage base (α : V) := by
  let P (a : V) := ∀ b ∈ a, relativeConstructibleStage base b ⊆ relativeConstructibleStage base a
  have defined : ℒₛₑₜ-predicate[V] P := by
    have stages := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous β before z atZ
  obtain ⟨f, seq, length, records, stage⟩ := stage_history base a
  rw [stage]
  unfold constructibleStep
  rw [length, if_neg (fun eq => not_mem_empty (eq ▸ before))]
  by_cases next : (a : V) = SetTheory.succ (⋃ˢ (a : V))
  · rw [if_pos next]
    have prior : ⋃ˢ (a : V) ∈ (a : V) := (congrArg (fun t : V => ⋃ˢ (a : V) ∈ t) next).mpr (mem_succ_self _)
    rw [records _ prior]
    apply stage_subset_definable (stages_transitive base (IsOrdinal.of_mem prior).toOrdinal)
    rcases mem_succ_iff.mp (next ▸ before) with same | earlier
    · exact same ▸ atZ
    · exact previous (IsOrdinal.of_mem prior).toOrdinal prior β earlier z atZ
  rw [if_neg next]
  have index : β ∈ lh f := length.symm ▸ before
  have value : relativeConstructibleStage base β ∈ range f :=
    mem_range_iff.mpr ⟨β, records β before ▸ seq.znth index⟩
  exact mem_sUnion_iff.mpr ⟨_, value, atZ⟩

theorem stages_subset (X : V) {α β : Ordinal V} (h : α ≤ β) :
    relativeConstructibleStage X (α : V) ⊆ relativeConstructibleStage X (β : V) := by
  rcases lt_or_eq_of_le h with before | rfl
  · exact stages_monotone X β α before
  · exact subset_refl _

theorem stage_in_class (X : V) (α : Ordinal V) : RelativeConstructible X (relativeConstructibleStage X (α : V)) :=
  ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ stage_mem_definable (relativeConstructibleStage X (α : V))⟩

theorem stage_zero (X : V) : relativeConstructibleStage X (∅ : V) = TransitiveClosure.transClosure ({X} : V) := by
  let zero : Ordinal V := ⟨∅, inferInstance⟩
  obtain ⟨f, _, length, _, stage⟩ := stage_history X zero
  change lh f = ∅ at length
  change relativeConstructibleStage X ∅ = _ at stage
  rw [stage, constructibleStep, ite_eq_left length]

theorem base_in_class (X : V) : RelativeConstructible X X := by
  exact ⟨∅, inferInstance, (stage_zero X).symm ▸
    TransitiveClosure.self_subset_transClosure (x := ({X} : V)) X (mem_singleton_iff.mpr rfl)⟩

theorem stage_zero_of_transitive {X : V} (transitive : IsTransitive X) :
    relativeConstructibleStage X (∅ : V) = insert X X := by
  rw [stage_zero]
  symm
  apply TransitiveClosure.eq_transClosure_of_subset_subset
  · intro y hy
    exact mem_insert.mpr (.inl (mem_singleton_iff.mp hy))
  · intro y hy
    have root : X ∈ TransitiveClosure.transClosure ({X} : V) :=
      TransitiveClosure.self_subset_transClosure X (mem_singleton_iff.mpr rfl)
    exact (mem_insert.mp hy).elim (fun eq => eq.symm ▸ root)
      (fun member => TransitiveClosure.isTransitive_transClosure.transitive X root y member)
  · constructor
    intro a ha x hx
    rcases mem_insert.mp ha with rfl | inside
    · exact mem_insert.mpr (.inr hx)
    · exact mem_insert.mpr (.inr (transitive.transitive a inside x hx))

theorem class_mem {X a b : V} (present : RelativeConstructible X a) (inside : b ∈ a) : RelativeConstructible X b := by
  obtain ⟨α, ordinal, present⟩ := present
  exact ⟨α, ordinal, (stages_transitive X ordinal.toOrdinal).transitive a present b inside⟩

theorem same_stage {X a b : V} (hasA : RelativeConstructible X a) (hasB : RelativeConstructible X b) :
    ∃ α : Ordinal V, a ∈ relativeConstructibleStage X (α : V) ∧ b ∈ relativeConstructibleStage X (α : V) := by
  obtain ⟨i, iOrd, inI⟩ := hasA
  obtain ⟨j, jOrd, inJ⟩ := hasB
  exact ⟨max iOrd.toOrdinal jOrd.toOrdinal, stages_subset X (le_max_left _ _) _ inI,
    stages_subset X (le_max_right _ _) _ inJ⟩

theorem class_pair {X a b : V} (hasA : RelativeConstructible X a) (hasB : RelativeConstructible X b) :
    RelativeConstructible X ({a, b} : V) := by
  obtain ⟨α, inA, inB⟩ := same_stage hasA hasB
  let S := relativeConstructibleStage X (α : V)
  let params : Fin 2 → Domain E S := ![⟨a, inA⟩, ⟨b, inB⟩]
  let φ : Turing.FirstOrder.MembershipFragment.Formula 3 := .imp ((.eq 0 1 : Turing.FirstOrder.MembershipFragment.Formula 3).negation) (.eq 0 2)
  have sub : ({a, b} : V) ⊆ S := by
    rintro x hx
    have eq : x = a ∨ x = b := by simpa using hx
    exact eq.elim (fun h => h.symm ▸ inA) (fun h => h.symm ▸ inB)
  have defined := subset_defined_in_stage φ params sub fun x => by
    classical
    change x.val ∈ ({a, b} : V) ↔ (x ≠ params 0 → x = params 1)
    simp [params, Subtype.ext_iff, imp_iff_not_or]
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ defined⟩

theorem class_inter {X A B : V} (hasA : RelativeConstructible X A) (hasB : RelativeConstructible X B) :
    RelativeConstructible X (A ∩ B) := by
  obtain ⟨α, inA, inB⟩ := same_stage hasA hasB
  let S := relativeConstructibleStage X (α : V)
  let parameters : Fin 2 → Domain E S := ![⟨A, inA⟩, ⟨B, inB⟩]
  let φ : Turing.FirstOrder.MembershipFragment.Formula 3 := (.mem 0 1 : Turing.FirstOrder.MembershipFragment.Formula 3).conjunction (.mem 0 2)
  have included : A ∩ B ⊆ S := fun x hx =>
    (stages_transitive X α).transitive A inA x (mem_inter_iff.mp hx).1
  have defined := subset_defined_in_stage φ parameters included fun x => by
    simp only [φ, Turing.FirstOrder.MembershipFragment.Formula.eval_conjunction, Turing.FirstOrder.MembershipFragment.Formula.eval]
    exact mem_inter_iff
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ defined⟩

theorem class_sdiff {X A B : V} (hasA : RelativeConstructible X A) (hasB : RelativeConstructible X B) :
    RelativeConstructible X (A \ B) := by
  obtain ⟨α, inA, inB⟩ := same_stage hasA hasB
  let S := relativeConstructibleStage X (α : V)
  let parameters : Fin 2 → Domain E S := ![⟨A, inA⟩, ⟨B, inB⟩]
  let φ : Turing.FirstOrder.MembershipFragment.Formula 3 := (.mem 0 1 : Turing.FirstOrder.MembershipFragment.Formula 3).conjunction
    ((.mem 0 2 : Turing.FirstOrder.MembershipFragment.Formula 3).negation)
  have included : A \ B ⊆ S := fun x hx =>
    (stages_transitive X α).transitive A inA x (mem_sdiff_iff.mp hx).1
  have defined := subset_defined_in_stage φ parameters included fun x => by
    simp only [φ, Turing.FirstOrder.MembershipFragment.Formula.eval_conjunction, Turing.FirstOrder.MembershipFragment.Formula.eval_negation, Turing.FirstOrder.MembershipFragment.Formula.eval]
    exact mem_sdiff_iff
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ defined⟩

theorem class_union {X A : V} (hasA : RelativeConstructible X A) : RelativeConstructible X (⋃ˢ A) := by
  obtain ⟨α, ordinal, inA⟩ := hasA
  let α' := ordinal.toOrdinal
  let S := relativeConstructibleStage X α
  have transitive := stages_transitive X α'
  let p : Domain E S := ⟨A, inA⟩
  let φ : Turing.FirstOrder.MembershipFragment.Formula 2 := .ex ((.mem 1 0 : Turing.FirstOrder.MembershipFragment.Formula 3).conjunction (.mem 0 2))
  have sub : ⋃ˢ A ⊆ S := by
    intro z hz
    obtain ⟨x, inside, belongs⟩ := mem_sUnion_iff.mp hz
    exact transitive.transitive x (transitive.transitive A inA x inside) z belongs
  have defined := subset_defined_in_stage φ (![p] : Fin 1 → Domain E S) sub fun z => by
    change z.val ∈ ⋃ˢ A ↔ ∃ x : Domain E S, ((.mem 1 0 : Turing.FirstOrder.MembershipFragment.Formula 3).conjunction (.mem 0 2)).eval
      (domainMem S) (Fin.cases x (Fin.cases z ![p]))
    simp only [Turing.FirstOrder.MembershipFragment.Formula.eval_conjunction, Turing.FirstOrder.MembershipFragment.Formula.eval, mem_sUnion_iff]
    exact ⟨fun ⟨x, hx, zx⟩ => ⟨⟨x, transitive.transitive A inA x hx⟩, zx, hx⟩,
      fun ⟨x, zx, hx⟩ => ⟨x.val, hx, zx⟩⟩
  exact ⟨α'.succ, α'.succ.ordinal, (stage_successor X α').symm ▸ defined⟩

end Turing.Theory.I0.Iteration.RelativeHierarchy
