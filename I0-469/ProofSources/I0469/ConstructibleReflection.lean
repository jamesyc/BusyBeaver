module
public import I0469.ConstructibleWitnesses
public import I0469.I0Witness

@[expose] public section
namespace PalomarI0469.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode I0451.Logic.ZFModel
open I0451.Identity (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem include_cons (X : V) (α : Ordinal V) {n : Nat} (y : Stage X α) (v : Fin n → Stage X α) :
    includeStage X α ∘ Fin.cases y v = Fin.cases (includeStage X α y) (includeStage X α ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem stage_eval_iff (X : V) (α : Ordinal V) {n : Nat} (φ : Formula n)
    (witnesses : StageWitnesses X α φ) (v : Fin n → Stage X α) :
    φ.eval (domainMem (relativeConstructibleStage X (α : V))) v ↔
      φ.eval (domainMemClass X) (includeStage X α ∘ v) := by
  induction φ with
  | mem i j => rfl
  | eq i j =>
    change (v i = v j) ↔ (includeStage X α (v i) = includeStage X α (v j))
    constructor
    · intro eq
      exact congrArg (includeStage X α) eq
    · intro eq
      exact Subtype.ext (congrArg (fun u : ConstructiblePoint X => u.val) eq)
  | bot => rfl
  | imp p q hp hq => exact (hp witnesses.1 v).imp (hq witnesses.2 v)
  | ex p ih =>
    change (∃ y : Stage X α, p.eval (domainMem _) (Fin.cases y v)) ↔
      ∃ y : ConstructiblePoint X, p.eval (domainMemClass X) (Fin.cases y (includeStage X α ∘ v))
    have read (y : Stage X α) := ih witnesses.1 (Fin.cases y v)
    simp only [include_cons] at read
    exact ⟨fun ⟨y, found⟩ => ⟨includeStage X α y, (read y).mp found⟩,
      fun h => by obtain ⟨y, found⟩ := witnesses.2 v h; exact ⟨y, (read y).mpr found⟩⟩

open I0451.Logic.SetFormulaPrograms

theorem containing_parameters {X : V} {n : Nat} (v : Fin n → ConstructiblePoint X) :
    ∃ α : Ordinal V, ∀ i, (v i).val ∈ relativeConstructibleStage X (α : V) := by
  induction n with
  | zero => exact ⟨⊥, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α, tail⟩ := ih (fun i => v i.succ)
    obtain ⟨b, ord, head⟩ := (v 0).property
    let β := ord.toOrdinal
    refine ⟨max α β, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact stages_subset X (le_max_right α β) _ head
    | succ i => exact stages_subset X (le_max_left α β) _ (tail i)

/-- A fixed first-order formula over the constructible class cuts out
a constructible subset of each constructible set. -/
theorem class_separation {X : V} (A : ConstructiblePoint X) {n : Nat} (φ : Formula (n + 1))
    (v : Fin n → ConstructiblePoint X) : ∃ B : ConstructiblePoint X, ∀ x : ConstructiblePoint X,
      x.val ∈ B.val ↔ x.val ∈ A.val ∧ φ.eval (domainMemClass X) (Fin.cases x v) := by
  obtain ⟨a, ord, inA⟩ := A.property
  obtain ⟨b, params⟩ := containing_parameters v
  let α := max ord.toOrdinal b
  obtain ⟨δ, beyond, reflects⟩ := reflecting_stage X α φ
  let S := relativeConstructibleStage X (δ : V)
  let vals (i : Fin n) : Stage X δ := ⟨(v i).val,
    stages_subset X (le_trans (le_max_right _ _) (le_of_lt beyond)) _ (params i)⟩
  have agrees : includeStage X δ ∘ vals = v := funext fun _ => Subtype.ext rfl
  have aIn : A.val ∈ S := stages_subset X (le_trans (le_max_left _ _) (le_of_lt beyond)) _ inA
  let read (x : V) := (ambient X φ).Eval (x :> fun i => (v i).val) id
  have readDef : ℒₛₑₜ-predicate[V] read := by
    let arguments : Fin (n + 1) → SetTheorySemiterm V 1 := #0 :> fun i => &((v i).val)
    refine ⟨(Rew.subst arguments) ▹ ambient X φ, fun e => ?_⟩
    have values : Semiterm.val e id ∘ arguments = e 0 :> fun i : Fin n => (v i).val := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [Semiformula.eval_substs, values]
  let found := sep S read readDef
  have spec (x : V) : x ∈ found ↔ x ∈ S ∧ read x := by simp [found, mem_sep_iff]
  have guard (x : ConstructiblePoint X) : read x.val ↔ φ.eval (domainMemClass X) (Fin.cases x v) := by
    have reading := ambient_eval X φ (Fin.cases x v)
    have values : (fun i : Fin (n + 1) => (Fin.cases (motive := fun _ => ConstructiblePoint X) x v i).val) =
        x.val :> fun i : Fin n => (v i).val := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [values] at reading
    exact reading
  have defined := subset_defined_in_stage φ vals (fun x hx => ((spec x).mp hx).1) fun x => by
    have readStage := stage_eval_iff X δ φ reflects (Fin.cases x vals)
    rw [include_cons, agrees] at readStage
    exact ((spec x.val).trans (and_iff_right x.property)).trans ((guard _).trans readStage.symm)
  have belongs : RelativeConstructible X found := ⟨δ.succ, δ.succ.ordinal, (stage_successor X δ).symm ▸ defined⟩
  refine ⟨⟨A.val ∩ found, class_inter A.property belongs⟩, fun x => ?_⟩
  rw [mem_inter_iff, spec, guard]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (stages_transitive X δ).transitive A.val aIn x.val h.1, h.2⟩⟩

end PalomarI0469.RelativeHierarchy

namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Identity (Formula)
open I0451.Logic.ZFModel (relativeConstructibleStage)
open I0451.Logic.SetAssignments (PreservesSatisfaction)
open RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

noncomputable def Witness.classMap {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : ConstructiblePoint X :=
  let image := (w.class_image x.property).exists
  ⟨Classical.choose image, (Classical.choose_spec image).1⟩

theorem Witness.classMap_at {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : MapAt X U x.val (w.classMap x).val :=
  (Classical.choose_spec (w.class_image x.property).exists).2

theorem Witness.classMap_nontrivial {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∃ x : ConstructiblePoint X, w.classMap x ≠ x := by
  let x : ConstructiblePoint X := ⟨κ, class_ordinal X w.criticalOrdinal.toOrdinal⟩
  refine ⟨x, fun eq => w.movesCritical ?_⟩
  have value := w.classMap_at x
  rwa [eq] at value

/-- The set-sized restriction proves class elementarity on any formula
reflected by the two stages. -/
theorem Witness.preserves_of_reflection {height κ lower X U graph g : V} (w : Witness height κ lower X U graph)
    (α β : Ordinal V)
    (restriction : Restricts X U (relativeConstructibleStage X (α : V)) (relativeConstructibleStage X (β : V)) g)
    (preserves : PreservesSatisfaction (relativeConstructibleStage X (α : V))
      (relativeConstructibleStage X (β : V)) g) {n : Nat} (φ : Formula n)
    (source : StageWitnesses X α φ) (target : StageWitnesses X β φ) (v : Fin n → Stage X α) :
    φ.eval (domainMemClass X) (includeStage X α ∘ v) ↔
      φ.eval (domainMemClass X) (w.classMap ∘ includeStage X α ∘ v) := by
  obtain ⟨f, acts, elementary⟩ := restriction.elementary preserves
  have agree : includeStage X β ∘ (f ∘ v) = w.classMap ∘ includeStage X α ∘ v := by
    funext i
    let x := includeStage X α (v i)
    let y := includeStage X β (f (v i))
    exact Subtype.ext ((w.class_image x.property).unique
      ⟨y.property, acts (v i)⟩ ⟨(w.classMap x).property, w.classMap_at x⟩)
  rw [← agree]
  exact (stage_eval_iff X α φ source v).symm.trans ((elementary φ v).trans (stage_eval_iff X β φ target (f ∘ v)))

end PalomarI0469.I0Witness
