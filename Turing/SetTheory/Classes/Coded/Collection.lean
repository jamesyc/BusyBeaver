module
public import Turing.SetTheory.Classes.Coded.Hierarchy

@[expose] public section

open Turing.SetTheory
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.ZFModel
open Turing.FirstOrder.MembershipFragment (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

private def WitnessAt (X : V) (R : V → V → Prop) (a i : V) : Prop :=
  ∃ b ∈ relativeConstructibleStage X i, R a b

private theorem witness_at_definable (X : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-relation[V] (WitnessAt X R) := by
  have stages := (relativeConstructibleStage_defines (V := V)).to_definable
  unfold WitnessAt
  definability

private def FirstStage (X : V) (R : V → V → Prop) (a i : V) : Prop :=
  IsOrdinal i ∧ WitnessAt X R a i ∧ ∀ j, IsOrdinal j → WitnessAt X R a j → i ⊆ j

private theorem first_stage_definable (X : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-relation[V] (FirstStage X R) := by
  have witness := witness_at_definable X R defined
  unfold FirstStage
  definability

private theorem first_stage_exists {X a : V} {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (witness : ∃ b, RelativeConstructible X b ∧ R a b) : ∃! i, FirstStage X R a i := by
  have test : ℒₛₑₜ-predicate[V] (WitnessAt X R a) := by
    have w := witness_at_definable X R defined
    definability
  obtain ⟨b, ⟨j, ordinal, included⟩, related⟩ := witness
  obtain ⟨i, present, least⟩ := exists_minimal _ test ⟨ordinal.toOrdinal, b, included, related⟩
  refine ⟨i, ⟨i.ordinal, present, fun k kOrdinal there => least kOrdinal.toOrdinal there⟩, ?_⟩
  intro k witness
  exact subset_antisymm (witness.2.2 i i.ordinal present) (least witness.1.toOrdinal witness.2.1)

/-- Collect witnesses in a single stage using the least stage that
contains a witness for each parameter in the given set. -/
theorem witnesses_in_stage {X A : V} (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (total : ∀ a ∈ A, ∃ b, RelativeConstructible X b ∧ R a b) :
    ∃ α : Ordinal V, ∀ a ∈ A, ∃ b ∈ relativeConstructibleStage X (α : V), R a b := by
  obtain ⟨indices, spec⟩ := replacement_rel_exists_of_mem_existsUnique A (FirstStage X R)
    (fun a inA => first_stage_exists defined (total a inA)) (first_stage_definable X R defined)
  let successors := repl SetTheory.succ (by definability) indices
  have contents (s : V) : s ∈ successors ↔ ∃ i ∈ indices, s = SetTheory.succ i := repl_spec _
  have ordered : IsOrdinal (⋃ˢ successors) := IsOrdinal.sUnion fun s contained => by
    obtain ⟨i, iIn, rfl⟩ := (contents s).mp contained
    obtain ⟨a, _, stage⟩ := (spec i).mp iIn
    letI : IsOrdinal i := stage.1
    exact IsOrdinal.succ
  refine ⟨ordered.toOrdinal, fun a inA => ?_⟩
  obtain ⟨i, stage, _⟩ := first_stage_exists defined (total a inA)
  have found : i ∈ indices := (spec i).mpr ⟨a, inA, stage⟩
  have earlier : i ∈ ⋃ˢ successors := mem_sUnion_iff.mpr
    ⟨SetTheory.succ i, (contents _).mpr ⟨i, found, rfl⟩, mem_succ_self i⟩
  obtain ⟨b, prior, has⟩ := stage.2.1
  exact ⟨b, stages_monotone X ordered.toOrdinal i earlier b prior, has⟩

theorem members_in_stage {X A : V} (members : ∀ a ∈ A, RelativeConstructible X a) :
    ∃ α : Ordinal V, A ⊆ relativeConstructibleStage X (α : V) := by
  obtain ⟨α, contains⟩ := witnesses_in_stage (fun a b : V => a = b) (by definability)
    (fun a inA => ⟨a, members a inA, rfl⟩)
  refine ⟨α, fun a inA => ?_⟩
  obtain ⟨b, inside, rfl⟩ := contains a inA
  exact inside

/-- The power set with membership restricted to the constructible class. -/
noncomputable def classPower (X A : V) : V := sep (℘ A) (RelativeConstructible X) (by
  have classGraph := (relativeConstructible_defines (V := V)).to_definable
  definability)

theorem mem_classPower (X A a : V) : a ∈ classPower X A ↔ a ⊆ A ∧ RelativeConstructible X a := by
  rw [classPower, mem_sep_iff, mem_power_iff]

theorem class_power {X A : V} (inClass : RelativeConstructible X A) : RelativeConstructible X (classPower X A) := by
  have members (a : V) (inside : a ∈ insert A (classPower X A)) : RelativeConstructible X a := by
    rcases mem_insert.mp inside with rfl | stored
    · exact inClass
    · exact ((mem_classPower X A a).mp stored).2
  obtain ⟨α, bounds⟩ := members_in_stage members
  let S := relativeConstructibleStage X (α : V)
  have aIn : A ∈ S := bounds A (mem_insert.mpr (.inl rfl))
  have subset : classPower X A ⊆ S := fun a ha => bounds a (mem_insert.mpr (.inr ha))
  let transitive := stages_transitive X α
  let φ : Formula 2 := (.imp (.mem 0 1) (.mem 0 2) : Formula 3).universal
  have definable := subset_defined_in_stage φ (![⟨A, aIn⟩] : Fin 1 → Domain E S) subset (fun x => by
    simp only [φ, Formula.eval_universal, Formula.eval, mem_classPower]
    change (x.val ⊆ A ∧ RelativeConstructible X x.val) ↔ ∀ z : Domain E S, z.val ∈ x.val → z.val ∈ A
    constructor
    · exact fun h z present => h.1 z.val present
    · intro included
      exact ⟨fun z present => included ⟨z, transitive.transitive x.val x.property z present⟩ present,
        ⟨α, α.ordinal, x.property⟩⟩)
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ definable⟩

end Turing.SetTheory.RelativeHierarchy
