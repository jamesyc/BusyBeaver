module
public import I0469.RankStage
public import I0451.AssignmentCode

@[expose] public section
namespace PalomarI0469.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode

def mapFormula : SetTheorySemisentence 2 :=
  “g D. (∀ p ∈ g, ∀ s ∈ p, ∀ x ∈ s, x ∈ D) ∧
    (∀ x ∈ D, ∃ y, !ClosedChoice.edgeFormula g x y ∧
      (∀ z, !ClosedChoice.edgeFormula g x z → z = y))”

def atomFormula : SetTheorySemisentence 3 :=
  “g i k. ∀ x y, (!ClosedChoice.edgeFormula g i x ∧ !ClosedChoice.edgeFormula g k y) → x ∈ y”

def stepFormula : SetTheorySemisentence 5 :=
  “g U i R S. ∃ h ∈ U, (h ∈ R → h ∈ S) ∧
    (∀ p, (p ∈ g ∧ p ∉ h) → ∀ a ∈ p, i ∈ a)”

def truthFormula : SetTheorySemisentence 3 :=
  “D U C. ((∀ g, g ∈ U ↔ !mapFormula g D) ∧
    (∀ i k, (i ∈ D ∧ k ∈ D) → ∃ R ∈ C, ∀ g ∈ U, (g ∈ R ↔ !atomFormula g i k))) ∧
    (∀ R S i, ((R ∈ C ∧ S ∈ C) ∧ i ∈ D) → ∃ W ∈ C, ∀ g ∈ U,
      (g ∈ W ↔ !stepFormula g U i R S))”

def identityFormula : SetTheorySemisentence 3 :=
  “D j C. ∀ R ∈ C, (∃ e ∈ R, ∀ x ∈ D, !ClosedChoice.edgeFormula e x x) → j ∈ R”

/-- The locked source's rank, truth family, and filled moved-parent
clauses, before the compiler's logical and variable normalization. -/
def sentence : SetTheorySentence :=
  “∃ C U j D,
    ((∃ L, !RankStage.stageFormula L D) ∧ (!truthFormula D U C ∧ !identityFormula D j C)) ∧
    !RankStage.movedFormula D j U”

variable {V : Type} [SetStructure V]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem edge_iff_at (g x y : V) : ClosedChoice.Edge g x y ↔ At E g x y := Iff.rfl

@[simp] theorem eval_map (g D : V) : mapFormula.Evalb ![g, D] ↔ IsMap E D g := by
  simp [mapFormula, IsMap, Bounded, edge_iff_at, Subtype.forall]

@[simp] theorem eval_atom (g i k : V) : atomFormula.Evalb ![g, i, k] ↔
    ∀ x y, At E g i x → At E g k y → x ∈ y := by
  simp [atomFormula, edge_iff_at, and_imp]

@[simp] theorem eval_step (g U i R S : V) : stepFormula.Evalb ![g, U, i, R, S] ↔
    ∃ h ∈ U, (h ∈ R → h ∈ S) ∧ Agree E i g h := by
  simp [stepFormula, Agree, and_imp]

theorem eval_truth (D U C : V) : truthFormula.Evalb ![D, U, C] ↔ TruthSets E D U C := by
  have mapReading (g D : V) : mapFormula.Eval (g :> fun _ : Fin 1 => D) Empty.elim ↔ IsMap E D g := by
    simpa only [Matrix.vec_single_eq_const] using eval_map g D
  have atomReading (g i k : V) : atomFormula.Eval (g :> i :> fun _ : Fin 1 => k) Empty.elim ↔
      ∀ x y, At E g i x → At E g k y → x ∈ y := by
    simpa only [Matrix.vec_single_eq_const] using eval_atom g i k
  have stepReading (g U i R S : V) :
      stepFormula.Eval (g :> U :> i :> R :> fun _ : Fin 1 => S) Empty.elim ↔
        ∃ h ∈ U, (h ∈ R → h ∈ S) ∧ Agree E i g h := by
    simpa only [Matrix.vec_single_eq_const] using eval_step g U i R S
  have reading : truthFormula.Evalb ![D, U, C] ↔
    ((∀ g, g ∈ U ↔ IsMap E D g) ∧
      (∀ i k, (i ∈ D ∧ k ∈ D) → ∃ R ∈ C, ∀ g ∈ U,
        (g ∈ R ↔ ∀ x y, At E g i x → At E g k y → x ∈ y))) ∧
    (∀ R S i, ((R ∈ C ∧ S ∈ C) ∧ i ∈ D) → ∃ W ∈ C, ∀ g ∈ U,
      (g ∈ W ↔ ∃ h ∈ U, (h ∈ R → h ∈ S) ∧ Agree E i g h)) := by
    simp [truthFormula, Matrix.comp_vecCons', Function.comp_def, mapReading, atomReading, stepReading]
  rw [reading]
  constructor
  · rintro ⟨⟨maps, atoms⟩, steps⟩
    exact ⟨maps, fun i k => atoms i k ⟨i.property, k.property⟩,
      fun i R S hR hS => steps R S i ⟨⟨hR, hS⟩, i.property⟩⟩
  · intro family
    exact ⟨⟨family.codes, fun i k hk => family.atom ⟨i, hk.1⟩ ⟨k, hk.2⟩⟩,
      fun R S i hi => family.close ⟨i, hi.2⟩ R S hi.1.1 hi.1.2⟩

def IdentityTransfer (D j C : V) : Prop :=
  ∀ R ∈ C, (∃ e ∈ R, ∀ x ∈ D, At E e x x) → j ∈ R

theorem eval_identity (D j C : V) : identityFormula.Evalb ![D, j, C] ↔ IdentityTransfer D j C := by
  simp [identityFormula, IdentityTransfer, edge_iff_at]

structure Witness (D j U C : V) : Prop where
  rank : ∃ L : V, (∀ a ∈ L, RankStage.Equation L a) ∧ D ∈ L
  truth : TruthSets E D U C
  identity : IdentityTransfer D j C
  moved : RankStage.Filled D j U

theorem models_iff_witness [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧ sentence ↔ ∃ C U j D : V, Witness D j U C := by
  have reading : V↓[ℒₛₑₜ] ⊧ sentence ↔ ∃ C U j D : V,
      ((∃ L : V, (∀ a ∈ L, RankStage.Equation L a) ∧ D ∈ L) ∧
        (TruthSets E D U C ∧ IdentityTransfer D j C)) ∧ RankStage.Filled D j U := by
    simp [sentence, models_iff, RankStage.eval_stage, eval_truth, eval_identity, RankStage.eval_moved]
  rw [reading]
  constructor
  · rintro ⟨C, U, j, D, ⟨r, t, idt⟩, moved⟩
    exact ⟨C, U, j, D, r, t, idt, moved⟩
  · rintro ⟨C, U, j, D, w⟩
    exact ⟨C, U, j, D, ⟨w.rank, w.truth, w.identity⟩, w.moved⟩

/-- The filled parent clause witnesses actual movement by the decoded
self-map. The graph's values are total on the represented domain. -/
theorem Witness.moved_map {D j U C : V} (w : Witness D j U C) (ops : SetOperations E) :
    ∃ f : Domain E D → Domain E D, Encodes E D j f ∧ ∃ x, f x ≠ x := by
  obtain ⟨f, represents⟩ := (is_map_iff_encodes ops).mp ((w.truth.codes j).mp w.moved.2)
  obtain ⟨p, inD, noLoop, _⟩ := w.moved.1
  let x : Domain E D := ⟨p, inD⟩
  refine ⟨f, represents, x, ?_⟩
  intro fixed
  exact noLoop ((edge_iff_at j p p).mpr ((represents.at_iff x p).mpr (congrArg Subtype.val fixed)))

end PalomarI0469.RankStatement
