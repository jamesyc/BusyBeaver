module
public import Turing.SetTheory.Classes.Coded.Basic
public import Turing.SetTheory.Recursion.DefinableIteration
public import Turing.FirstOrder.MembershipFragment
public import Turing.Store

public section

open Turing.SetTheory
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.SetFormulaPrograms Turing.SetTheory.Coding.ZFModel
open Turing.FirstOrder.MembershipFragment (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

abbrev domainMemClass (X : V) (a b : ConstructiblePoint X) : Prop := a.val ∈ b.val

abbrev Stage (X : V) (α : Ordinal V) := Domain E (relativeConstructibleStage X (α : V))

@[expose] def includeStage (X : V) (α : Ordinal V) : Stage X α → ConstructiblePoint X :=
  fun x => ⟨x.val, ⟨α, α.ordinal, x.property⟩⟩

/-- Witnesses to each existential subformula with parameters from the
stage can be chosen from the same stage. -/
@[expose] def StageWitnesses (X : V) (α : Ordinal V) : {n : Nat} → Formula n → Prop
  | _, .mem _ _ | _, .eq _ _ | _, .bot => True
  | _, .imp p q => StageWitnesses X α p ∧ StageWitnesses X α q
  | n, .ex body => StageWitnesses X α body ∧
    ∀ v : Fin n → Stage X α,
      (∃ y, body.eval (domainMemClass X) (Fin.cases y (includeStage X α ∘ v))) →
        ∃ y : Stage X α, body.eval (domainMemClass X)
          (Fin.cases (includeStage X α y) (includeStage X α ∘ v))

private def ReadAt (X : V) {n : Nat} (φ : Formula (n + 1)) (args y : V) : Prop :=
  (ambient X φ).Eval (y :> fun i => znth args (i.rev.val : V)) id

private theorem read_at_definable (X : V) {n : Nat} (φ : Formula (n + 1)) : ℒₛₑₜ-relation[V] (ReadAt X φ) := by
  have evaluation : (ℒₛₑₜ).Definable (fun p : Fin (n + 1) → V => (ambient X φ).Eval p id) :=
    ⟨ambient X φ, fun _ => Iff.rfl⟩
  let args (i : Fin (n + 1)) (v : Fin 2 → V) := (v 1 :> fun j : Fin n => znth (v 0) (j.rev.val : V)) i
  have parts (i : Fin (n + 1)) : (ℒₛₑₜ).DefinableFunction (args i) := by
    cases i using Fin.cases with
    | zero =>
      change (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => v 1)
      definability
    | succ i =>
      change (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => znth (v 0) (i.rev.val : V))
      definability
  exact Definable.substitution (f := args) evaluation parts

private def WitnessBound (X : V) {n : Nat} (φ : Formula (n + 1)) (a b : V) : Prop :=
  ∀ args ∈ tupleUniverse (relativeConstructibleStage X a),
    (∃ y, RelativeConstructible X y ∧ ReadAt X φ args y) →
    ∃ y ∈ relativeConstructibleStage X b, ReadAt X φ args y

private theorem class_read_definable (X : V) {n : Nat} (φ : Formula (n + 1)) :
    ℒₛₑₜ-predicate[V] (fun args => ∃ y, RelativeConstructible X y ∧ ReadAt X φ args y) := by
  have read : ℒₛₑₜ-relation[V] (fun y args => ReadAt X φ args y) :=
    (read_at_definable X φ).retraction ![1, 0]
  have classGraph := (relativeConstructible_defines (V := V)).to_definable
  definability

private theorem fix_first (X : V) (i : Fin 2) :
    (ℒₛₑₜ).DefinableFunction (![fun _ : Fin 1 → V => X, fun v => v 0] i) := by
  cases i using Fin.cases with
  | zero => exact DefinableFunction.const X
  | succ j =>
    have eq : j = 0 := Subsingleton.elim _ _
    subst j
    exact DefinableFunction.projection 0

private theorem witness_bound_definable (X : V) {n : Nat} (φ : Formula (n + 1)) :
    ℒₛₑₜ-relation[V] (WitnessBound X φ) := by
  let inTuples (a args : V) := args ∈ tupleUniverse (relativeConstructibleStage X a)
  have stageDefined : ℒₛₑₜ-function₁[V] (relativeConstructibleStage X) :=
    DefinableFunction.substitution (f := ![(fun _ : Fin 1 → V => X), (fun v => v 0)])
      (relativeConstructibleStage_defines (V := V)).to_definable (fix_first X)
  letI := stageDefined
  have tuplesDefined : ℒₛₑₜ-relation[V] inTuples := by
    letI : ℒₛₑₜ-relation[V] (fun a t => t ∈ tupleUniverse a) := (tupleUniverse_defines (V := V)).to_definable
    have atStage : (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => relativeConstructibleStage X (v 0)) :=
      DefinableFunction₁.comp (DefinableFunction.projection 0)
    exact DefinableRel.comp (P := fun a t => t ∈ tupleUniverse a) atStage (DefinableFunction.projection 1)
  have argsFirst : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => inTuples (v 1) (v 0)) :=
    tuplesDefined.retraction ![1, 0]
  have eligible : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∃ y, RelativeConstructible X y ∧ ReadAt X φ (v 0) y) :=
    (class_read_definable X φ).retraction ![0]
  have read : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => ReadAt X φ (v 1) (v 0)) :=
    (read_at_definable X φ).retraction ![1, 0]
  have inside : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ relativeConstructibleStage X (v 3)) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction₁.comp (DefinableFunction.projection 3))
      (DefinableFunction.projection 0)
  have hasOutput : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∃ y ∈ relativeConstructibleStage X (v 2), ReadAt X φ (v 0) y) :=
    Definable.exs (inside.and read)
  exact Definable.all (argsFirst.imp (eligible.imp hasOutput))

private theorem witness_bound_exists (X : V) (a : V) {n : Nat} (φ : Formula (n + 1)) :
    ∃ β : Ordinal V, WitnessBound X φ a (β : V) := by
  let P (args : V) := ∃ y, RelativeConstructible X y ∧ ReadAt X φ args y
  have relation := read_at_definable X φ
  let eligible : V := sep (tupleUniverse (relativeConstructibleStage X a)) P (class_read_definable X φ)
  have selected (args : V) : args ∈ eligible ↔ args ∈ tupleUniverse (relativeConstructibleStage X a) ∧ P args := by
    simp only [eligible, mem_sep_iff]
  obtain ⟨β, bound⟩ := witnesses_in_stage (X := X) (A := eligible) (ReadAt X φ) relation fun args ha =>
    ((selected args).mp ha).2
  exact ⟨β, fun args tuple available => bound args ((selected args).mpr ⟨tuple, available⟩)⟩

private def BoundsSubformulas (X a b : V) : {n : Nat} → Formula n → Prop
  | _, .mem _ _ | _, .eq _ _ | _, .bot => True
  | _, .imp p q => BoundsSubformulas X a b p ∧ BoundsSubformulas X a b q
  | _, .ex p => BoundsSubformulas X a b p ∧ WitnessBound X p a b

private theorem bounds_definable (X : V) {n : Nat} (φ : Formula n) :
    ℒₛₑₜ-relation[V] (fun a b => BoundsSubformulas X a b φ) := by
  induction φ with
  | mem | eq | bot => change ℒₛₑₜ-relation[V] (fun (_ _ : V) => True); definability
  | imp _ _ hp hq => exact hp.and hq
  | ex p hp => exact hp.and (witness_bound_definable X p)

private theorem extend_bounds (X a : V) {n : Nat} (φ : Formula n) {b c : Ordinal V} (larger : b ≤ c)
    (bounds : BoundsSubformulas X a (b : V) φ) : BoundsSubformulas X a (c : V) φ := by
  induction φ with
  | mem | eq | bot => trivial
  | imp _ _ hp hq => exact ⟨hp bounds.1, hq bounds.2⟩
  | ex p hp =>
    refine ⟨hp bounds.1, fun args inside avail => ?_⟩
    obtain ⟨y, atB, read⟩ := bounds.2 args inside avail
    exact ⟨y, stages_subset X larger y atB, read⟩

private theorem narrow_parameters (X : V) {n : Nat} (φ : Formula n) {a b : Ordinal V} (earlier : a ≤ b) {c : V}
    (bounds : BoundsSubformulas X b.val c φ) : BoundsSubformulas X a.val c φ := by
  induction φ with
  | mem | eq | bot => trivial
  | imp p q hp hq => exact ⟨hp bounds.1, hq bounds.2⟩
  | ex p hp =>
    refine ⟨hp bounds.1, fun args inside available => ?_⟩
    obtain ⟨seq, finite, bounded⟩ := (mem_tupleUniverse _ _).mp inside
    have larger : args ∈ tupleUniverse (relativeConstructibleStage X b.val) :=
      (mem_tupleUniverse _ _).mpr ⟨seq, finite, subset_trans bounded (stages_subset X earlier)⟩
    exact bounds.2 args larger available

private theorem bounds_exist (X a : V) {n : Nat} (φ : Formula n) :
    ∃ b : Ordinal V, BoundsSubformulas X a (b : V) φ := by
  induction φ with
  | mem | eq | bot => exact ⟨⊥, trivial⟩
  | imp p q hp hq =>
    obtain ⟨b, pb⟩ := hp
    obtain ⟨c, qc⟩ := hq
    exact ⟨max b c, extend_bounds X a p (le_max_left b c) pb, extend_bounds X a q (le_max_right b c) qc⟩
  | ex p hp =>
    obtain ⟨b, pb⟩ := hp
    obtain ⟨c, qc⟩ := witness_bound_exists X a p
    let d := max b c
    refine ⟨d, extend_bounds X a p (le_max_left b c) pb, fun args inside avail => ?_⟩
    obtain ⟨y, inC, read⟩ := qc args inside avail
    exact ⟨y, stages_subset X (le_max_right b c) y inC, read⟩

/-- The least stage that contains the current stage's witnesses for every
existential subformula. Its index is strictly above the current index. -/
def LeastGrowth (X : V) {n : Nat} (φ : Formula n) (a b : V) : Prop :=
  IsOrdinal b ∧ a ∈ b ∧ BoundsSubformulas X a b φ ∧
    ∀ c, IsOrdinal c → a ∈ c → BoundsSubformulas X a c φ → b ⊆ c

theorem LeastGrowth.ordinal {X a b : V} {n : Nat} {φ : Formula n} (growth : LeastGrowth X φ a b) : IsOrdinal b :=
  growth.1

theorem least_growth_definable (X : V) {n : Nat} (φ : Formula n) :
    ℒₛₑₜ-relation[V] (LeastGrowth X φ) := by
  have bounds := bounds_definable X φ
  have ordinal : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => IsOrdinal (v 1)) := by definability
  have growth : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ v 1) := by definability
  have eligible : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => IsOrdinal (v 0) ∧ v 1 ∈ v 0) := by definability
  have available : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => BoundsSubformulas X (v 1) (v 0) φ) :=
    bounds.retraction ![1, 0]
  have least : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 2 ⊆ v 0) := by definability
  have compared : ℒₛₑₜ-relation[V] (fun a b =>
      ∀ c, IsOrdinal c → a ∈ c → BoundsSubformulas X a c φ → b ⊆ c) :=
    Definable.all ((eligible.imp (available.imp least)).of_iff (fun _ => and_imp.symm))
  exact ordinal.and (growth.and (bounds.and compared))

/-- Least ordinal for each successor step of the reflection sequence.
The growth relation is first-order definable in the ambient model. -/
theorem least_growth_exists (X : V) (a : Ordinal V) {n : Nat} (φ : Formula n) :
    ∃! b, LeastGrowth X φ (a : V) b := by
  let P (b : V) := (a : V) ∈ b ∧ BoundsSubformulas X (a : V) b φ
  have defined : ℒₛₑₜ-predicate[V] P := by
    have bounds := bounds_definable X φ
    have fixed : ℒₛₑₜ-predicate[V] (fun b => BoundsSubformulas X (a : V) b φ) :=
      bounds.substitution (f := ![fun _ : Fin 1 → V => (a : V), fun v => v 0]) (fix_first (a : V))
    unfold P
    definability
  obtain ⟨c, adequate⟩ := bounds_exist X (a : V) φ
  let d := max a.succ c
  have larger : a < d := (show a < a.succ by simp).trans_le (le_max_left _ _)
  have ready : P (d : V) := ⟨larger, extend_bounds X (a : V) φ (le_max_right _ _) adequate⟩
  obtain ⟨b, hb, least⟩ := exists_minimal P defined ⟨d, ready⟩
  refine ⟨b, ⟨b.ordinal, hb.1, hb.2, fun e ordinal beyond bounded => least ordinal.toOrdinal ⟨beyond, bounded⟩⟩, ?_⟩
  intro e chosen
  exact subset_antisymm (chosen.2.2.2 b b.ordinal hb.1 hb.2)
    (least chosen.1.toOrdinal ⟨chosen.2.1, chosen.2.2.1⟩)

private theorem witnesses_of_bound (X : V) (α β : Ordinal V) {n : Nat} (φ : Formula (n + 1))
    (bound : WitnessBound X φ (α : V) (β : V)) (v : Fin n → Stage X α)
    (existsY : ∃ y : ConstructiblePoint X, φ.eval (domainMemClass X) (Fin.cases y (includeStage X α ∘ v))) :
    ∃ z : Stage X β, φ.eval (domainMemClass X) (Fin.cases (includeStage X β z) (includeStage X α ∘ v)) := by
  let S := relativeConstructibleStage X (α : V)
  obtain ⟨args, matched⟩ := matching_arguments_exist v
  have read (y : ConstructiblePoint X) : ReadAt X φ args y.val ↔
      φ.eval (domainMemClass X) (Fin.cases y (includeStage X α ∘ v)) := by
    have operands : (fun i : Fin (n + 1) =>
        (Fin.cases (motive := fun _ => ConstructiblePoint X) y (includeStage X α ∘ v) i).val) =
        (y.val :> fun i : Fin n => znth args (i.rev.val : V)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (matched.reads i).symm
    have eval := ambient_eval X φ (Fin.cases y (includeStage X α ∘ v))
    rw [operands] at eval
    exact eval
  obtain ⟨y, witnesses⟩ := existsY
  have properTuple : args ∈ tupleUniverse S := (mem_tupleUniverse S args).mpr
    ⟨matched.tuple.1, matched.tuple.2.1.symm ▸ ofNat_mem_ω n, matched.tuple.2.2⟩
  obtain ⟨z, inside, found⟩ := bound args properTuple ⟨y.val, y.property, (read y).mpr witnesses⟩
  exact ⟨⟨z, inside⟩, (read (includeStage X β ⟨z, inside⟩)).mp found⟩

/-- For a fixed formula and one stage of parameters, collect witnesses
to its existential assertion in a single later stage. -/
theorem exists_witness_stage (X : V) (α : Ordinal V) {n : Nat} (φ : Formula (n + 1)) :
    ∃ β : Ordinal V, α ≤ β ∧ ∀ v : Fin n → Stage X α,
      (∃ y : ConstructiblePoint X, φ.eval (domainMemClass X) (Fin.cases y (includeStage X α ∘ v))) →
      ∃ y : Stage X β, φ.eval (domainMemClass X) (Fin.cases (includeStage X β y) (includeStage X α ∘ v)) := by
  obtain ⟨γ, bound⟩ := witness_bound_exists X (α : V) φ
  refine ⟨max α γ, le_max_left _ _, fun v found => ?_⟩
  obtain ⟨z, reads⟩ := witnesses_of_bound X α γ φ bound v found
  let y : Stage X (max α γ) := ⟨z.val, stages_subset X (le_max_right α γ) _ z.property⟩
  have same : includeStage X (max α γ) y = includeStage X γ z := Subtype.ext rfl
  exact ⟨y, same.symm ▸ reads⟩

/-- The reflection bound is a monotone definable operation on ordinals. -/
theorem least_growth_function (X : V) {n : Nat} (φ : Formula n) :
    ∃ F : V → V, (ℒₛₑₜ-function₁[V] F) ∧
      (∀ a : Ordinal V, LeastGrowth X φ a.val (F a.val)) ∧
      ∀ a b : Ordinal V, a ≤ b → F a.val ⊆ F b.val := by
  let R (a b : V) := (IsOrdinal a ∧ LeastGrowth X φ a b) ∨ (¬IsOrdinal a ∧ b = ∅)
  have unique (a : V) : ∃! b, R a b := by
    by_cases ordinal : IsOrdinal a
    · simpa [R, ordinal] using least_growth_exists X ordinal.toOrdinal φ
    · simp [R, ordinal, existsUnique_eq]
  let next (a : V) := Classical.choose! (unique a)
  have chosen (a b : V) : b = next a ↔ R a b := Classical.choose!_eq_iff_right (unique a)
  have nextDefined : ℒₛₑₜ-function₁[V] next := by
    have graph : ℒₛₑₜ-relation[V] R := by
      have least := least_growth_definable X φ
      unfold R
      definability
    exact Definable.of_iff (graph.retraction ![1, 0]) (fun v => chosen (v 1) (v 0))
  have reads (a : Ordinal V) : LeastGrowth X φ a.val (next a.val) :=
    (((chosen a.val (next a.val)).mp rfl).resolve_right fun other => other.1 a.ordinal).2
  refine ⟨next, nextDefined, reads, fun a b earlier => ?_⟩
  exact (reads a).2.2.2 _ (reads b).1
    (show a.val ∈ next b.val from lt_of_le_of_lt earlier
      (show b < (reads b).1.toOrdinal from (reads b).2.1))
    (narrow_parameters X φ earlier (reads b).2.2.1)

private theorem growth_iteration (X : V) (α : Ordinal V) {n : Nat} (φ : Formula n) :
    ∃ r : V → V, (ℒₛₑₜ-function₁[V] r) ∧ r 0 = (α : V) ∧ ∀ i ∈ (ω : V),
      IsOrdinal (r i) ∧ LeastGrowth X φ (r i) (r (SetTheory.succ i)) := by
  obtain ⟨next, nextDefined, reads, _⟩ := least_growth_function X φ
  obtain ⟨r, defined, init, step⟩ := definable_iteration (α : V) next nextDefined
  have grow (i : V) (hi : i ∈ (ω : V)) (ordinal : IsOrdinal (r i)) : LeastGrowth X φ (r i) (r (SetTheory.succ i)) := by
    rw [step i hi]
    exact reads ordinal.toOrdinal
  have ordered : ∀ i ∈ (ω : V), IsOrdinal (r i) := by
    apply naturalNumber_induction
    · definability
    · exact init.symm ▸ α.ordinal
    · exact fun i hi ih => (grow i hi ih).1
  exact ⟨r, defined, init, fun i hi => ⟨ordered i hi, grow i hi (ordered i hi)⟩⟩

private theorem common_parameter_stage (X : V) {δ : Ordinal V} (seed : Ordinal V) (initial : seed < δ)
    (nonzero : (δ : V) ≠ ∅) (limit : (δ : V) ≠ SetTheory.succ (⋃ˢ (δ : V)))
    {n : Nat} (v : Fin n → Stage X δ) :
    ∃ β : Ordinal V, β < δ ∧ ∀ i, (v i).val ∈ relativeConstructibleStage X (β : V) := by
  induction n with
  | zero => exact ⟨seed, initial, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, low, tail⟩ := ih (fun i => v i.succ)
    obtain ⟨γ, below, head⟩ := (mem_stage_limit X δ nonzero limit (v 0).val).mp (v 0).property
    let γ' := (IsOrdinal.of_mem below).toOrdinal
    refine ⟨max β γ', max_lt_iff.mpr ⟨low, below⟩, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact stages_subset X (le_max_right β γ') _ head
    | succ i => exact stages_subset X (le_max_left β γ') _ (tail i)

private theorem witnesses_of_cofinal (X : V) {δ : Ordinal V} (seed : Ordinal V) (initial : seed < δ)
    (nonzero : (δ : V) ≠ ∅) (limit : (δ : V) ≠ SetTheory.succ (⋃ˢ (δ : V)))
    {n : Nat} (φ : Formula n)
    (cover : ∀ β < δ, ∃ a b : Ordinal V, β ≤ a ∧ b < δ ∧ BoundsSubformulas X (a : V) (b : V) φ) :
    StageWitnesses X δ φ := by
  induction φ with
  | mem | eq | bot => trivial
  | imp p q hp hq =>
    have each {ξ : Nat} {body : Formula ξ}
        (projects : ∀ a b : V, BoundsSubformulas X a b (.imp p q) → BoundsSubformulas X a b body) :
        ∀ β < δ, ∃ a b : Ordinal V, β ≤ a ∧ b < δ ∧ BoundsSubformulas X (a : V) (b : V) body := by
      intro β small
      obtain ⟨a, b, large, below, bounds⟩ := cover β small
      exact ⟨a, b, large, below, projects _ _ bounds⟩
    exact ⟨hp (each fun _ _ h => h.1), hq (each fun _ _ h => h.2)⟩
  | ex p hp =>
    refine ⟨hp (fun β small => ?_), fun v nonempty => ?_⟩
    · obtain ⟨a, b, large, below, bounds⟩ := cover β small
      exact ⟨a, b, large, below, bounds.1⟩
    · obtain ⟨β, low, here⟩ := common_parameter_stage X seed initial nonzero limit v
      obtain ⟨a, b, large, below, bounds⟩ := cover β low
      let params (i : Fin _ ) : Stage X a := ⟨(v i).val, stages_subset X large _ (here i)⟩
      have same : includeStage X a ∘ params = includeStage X δ ∘ v :=
        funext fun _ => Subtype.ext rfl
      obtain ⟨y, reads⟩ := witnesses_of_bound X a b p bounds.2 params (same.symm ▸ nonempty)
      let out : Stage X δ := ⟨y.val, stages_subset X (le_of_lt below) _ y.property⟩
      have image : includeStage X b y = includeStage X δ out := Subtype.ext rfl
      exact ⟨out, image ▸ same ▸ reads⟩

/-- A stage closed under the growth bounds reflects the given formula. -/
theorem stage_witnesses_of_growth_closure (X : V) (seed δ : Ordinal V) (initial : seed < δ) {n : Nat} (φ : Formula n)
    (closed : ∀ a : Ordinal V, a < δ → ∃ b : Ordinal V, b < δ ∧ LeastGrowth X φ a.val b.val) :
    StageWitnesses X δ φ := by
  have nonzero : δ.val ≠ ∅ := fun eq => not_mem_empty (eq ▸ (show seed.val ∈ δ.val from initial))
  have limit : δ.val ≠ SetTheory.succ (⋃ˢ δ.val) := by
    intro eq
    have topIn : ⋃ˢ δ.val ∈ δ.val :=
      Eq.mpr (congrArg (fun b : V => ⋃ˢ δ.val ∈ b) eq) (mem_succ_self _)
    let top := (δ.ordinal.of_mem topIn).toOrdinal
    obtain ⟨b, below, grows⟩ := closed top topIn
    have inB : b.val ∈ SetTheory.succ (⋃ˢ δ.val) :=
      Eq.mp (congrArg (fun t : V => b.val ∈ t) eq) (show b.val ∈ δ.val from below)
    rcases mem_succ_iff.mp inB with same | before
    · exact mem_irrefl top.val (Eq.mp (congrArg (fun t : V => top.val ∈ t) same) grows.2.1)
    · exact mem_irrefl b.val (b.ordinal.toIsTransitive.transitive _ grows.2.1 _ before)
  apply witnesses_of_cofinal X seed initial nonzero limit φ
  intro a small
  obtain ⟨b, below, grows⟩ := closed a small
  exact ⟨a, b, le_rfl, below, grows.2.2.1⟩

/-- Each fixed formula reflects in arbitrarily late constructible stages.
The sequence indexing the stages is a set of the model. -/
theorem reflecting_stage (X : V) (α : Ordinal V) {n : Nat} (φ : Formula n) :
    ∃ δ : Ordinal V, α < δ ∧ StageWitnesses X δ φ := by
  obtain ⟨r, defined, init, grow⟩ := growth_iteration X α φ
  obtain ⟨indices, memIndices⟩ := replacement_exists (ω : V) r defined
  have indexed (i : V) (hi : i ∈ (ω : V)) : r i ∈ indices := (memIndices _).mpr ⟨i, hi, rfl⟩
  have ord : IsOrdinal (⋃ˢ indices) := IsOrdinal.sUnion fun e he => by
    obtain ⟨i, hi, rfl⟩ := (memIndices e).mp he
    exact (grow i hi).1
  let δ := ord.toOrdinal
  have within (i : V) (hi : i ∈ (ω : V)) : r i ∈ (δ : V) :=
    mem_sUnion_iff.mpr ⟨r (SetTheory.succ i), indexed _ (ω_succ_closed hi), (grow i hi).2.2.1⟩
  have initial : α < δ := Ordinal.lt_def.mpr (by simpa only [init] using within 0 zero_mem_ω)
  have cofinal (b : V) (below : b ∈ (δ : V)) : ∃ i ∈ (ω : V), b ∈ r i := by
    obtain ⟨d, hd, inside⟩ := mem_sUnion_iff.mp below
    obtain ⟨i, hi, rfl⟩ := (memIndices d).mp hd
    exact ⟨i, hi, inside⟩
  have nonzero : (δ : V) ≠ ∅ := fun empty => not_mem_empty (empty ▸ Ordinal.lt_def.mp initial)
  have limit : (δ : V) ≠ SetTheory.succ (⋃ˢ (δ : V)) := by
    intro eq
    obtain ⟨i, hi, prior⟩ := cofinal _ (eq.symm ▸ mem_succ_self (⋃ˢ (δ : V)))
    rcases mem_succ_iff.mp (eq ▸ within i hi) with same | earlier
    · exact mem_irrefl _ (same ▸ prior)
    · exact mem_irrefl _ ((grow i hi).1.toIsTransitive.transitive _ prior _ earlier)
  refine ⟨δ, initial, witnesses_of_cofinal X α initial nonzero limit φ fun β below => ?_⟩
  obtain ⟨i, hi, before⟩ := cofinal (β : V) below
  let a := (grow i hi).1.toOrdinal
  let b := (grow i hi).2.1.toOrdinal
  exact ⟨a, b, le_of_lt before, within _ (ω_succ_closed hi), (grow i hi).2.2.2.1⟩

end Turing.SetTheory.RelativeHierarchy
