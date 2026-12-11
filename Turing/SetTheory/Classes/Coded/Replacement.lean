module
public import Turing.SetTheory.Classes.Coded.Reflection
public import Turing.SetTheory.Coding.MembershipFormula
public import Turing.SetTheory.Graphs.DefinableClosure

public section

open Turing.SetTheory
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.FirstOrder.MembershipFragment (Formula)
open Turing.SetTheory.Coding.ZFModel

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem class_mem_relation (X : V) :
    (fun x y : ConstructiblePoint X => x ∈ y) = domainMemClass X := rfl

private theorem class_mem_val {X : V} (x y : ConstructiblePoint X) :
    x.val ∈ y.val ↔ x ∈ y := Iff.rfl

private theorem image_formula {X : V} (A : ConstructiblePoint X) {n : Nat} (φ : Formula (n + 2))
    (params : Fin n → ConstructiblePoint X) :
    ∃ ψ : Formula ((n + 1) + 1), ∀ y : ConstructiblePoint X,
      ψ.eval (domainMemClass X) (Fin.cases y (Fin.cases A params)) ↔
        ∃ x : ConstructiblePoint X, x.val ∈ A.val ∧ φ.eval (domainMemClass X) (Fin.cases x (Fin.cases y params)) := by
  let insert : Fin (n + 2) → Fin ((n + 1) + 2) := Fin.cases 0 (Fin.cases 1 (Fin.succ ∘ Fin.succ ∘ Fin.succ))
  refine ⟨.ex ((Formula.mem 0 2).conjunction (MembershipFormula.rename φ insert)), fun y => ?_⟩
  simp only [Formula.eval, Formula.eval_conjunction, MembershipFormula.rename_eval]
  apply exists_congr fun x => ?_
  have args : Fin.cases x (Fin.cases y (Fin.cases A params)) ∘ insert = Fin.cases x (Fin.cases y params) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [args]
  rfl

/-- Ambient Replacement bounds the range of a constructible-class
function. Separation over that stage then places its range in the class. -/
theorem class_replacement {X : V} (A : ConstructiblePoint X) {n : Nat} (φ : Formula (n + 2))
    (params : Fin n → ConstructiblePoint X)
    (total : ∀ x : ConstructiblePoint X, ∃! y : ConstructiblePoint X,
      φ.eval (domainMemClass X) (Fin.cases x (Fin.cases y params))) :
    ∃ B : ConstructiblePoint X, ∀ y : ConstructiblePoint X, y.val ∈ B.val ↔
      ∃ x : ConstructiblePoint X, x.val ∈ A.val ∧ φ.eval (domainMemClass X) (Fin.cases x (Fin.cases y params)) := by
  let read (x y : V) := (ambient X φ).Eval (x :> y :> fun i => (params i).val) id
  have simple : ℒₛₑₜ-relation[V] read := by
    let terms : Fin (n + 2) → SetTheorySemiterm V 2 := #0 :> #1 :> fun i => &((params i).val)
    refine ⟨(Rew.subst terms) ▹ ambient X φ, fun env => ?_⟩
    have inputs : Semiterm.val env id ∘ terms = env 0 :> env 1 :> fun i => (params i).val := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    rw [Semiformula.eval_substs, inputs]
  let R (x y : V) := RelativeConstructible X y ∧ read x y
  have defined : ℒₛₑₜ-relation[V] R := by
    have belongs := (relativeConstructible_defines (V := V)).to_definable
    unfold R
    definability
  have holds (x y : ConstructiblePoint X) : R x.val y.val ↔
      φ.eval (domainMemClass X) (Fin.cases x (Fin.cases y params)) := by
    have values : (fun i : Fin (n + 2) =>
        ((Fin.cases (motive := fun _ => ConstructiblePoint X) x (Fin.cases y params)) i).val) =
        x.val :> y.val :> fun i : Fin n => (params i).val := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    have evaluation := ambient_eval X φ (Fin.cases x (Fin.cases y params))
    rw [values] at evaluation
    exact (and_iff_right y.property).trans evaluation
  have unique (x : V) (inA : x ∈ A.val) : ∃! y, R x y := by
    let p : ConstructiblePoint X := ⟨x, class_mem A.property inA⟩
    obtain ⟨y, sat, only⟩ := total p
    exact ⟨y.val, (holds p y).mpr sat, fun z relates =>
      congrArg Subtype.val (only ⟨z, relates.1⟩ ((holds p ⟨z, relates.1⟩).mp relates))⟩
  obtain ⟨range, image⟩ := replacement_rel_exists_of_mem_existsUnique A.val R unique defined
  have member (y : ConstructiblePoint X) : y.val ∈ range ↔
      ∃ x : ConstructiblePoint X, x.val ∈ A.val ∧ φ.eval (domainMemClass X) (Fin.cases x (Fin.cases y params)) := by
    constructor
    · intro hy
      obtain ⟨x, hx, sat⟩ := (image _).mp hy
      let p : ConstructiblePoint X := ⟨x, class_mem A.property hx⟩
      exact ⟨p, hx, (holds p y).mp sat⟩
    · rintro ⟨x, hx, sat⟩
      exact (image _).mpr ⟨x.val, hx, (holds x y).mpr sat⟩
  obtain ⟨δ, bounded⟩ := members_in_stage (X := X) (A := range) fun y hy => by
    obtain ⟨_, _, sat⟩ := (image y).mp hy
    exact sat.1
  let S := relativeConstructibleStage X (δ : V)
  let container : ConstructiblePoint X := ⟨S, stage_in_class X δ⟩
  obtain ⟨ψ, reads⟩ := image_formula A φ params
  obtain ⟨B, spec⟩ := class_separation container ψ (Fin.cases A params)
  refine ⟨B, fun y => ?_⟩
  rw [spec, reads y, ← member y]
  exact ⟨And.right, fun inside => ⟨bounded _ inside, inside⟩⟩

private theorem separates_definable {X : V} (A : ConstructiblePoint X) (P : ConstructiblePoint X → Prop)
    (defined : ℒₛₑₜ-predicate P) : ∃ B : ConstructiblePoint X, ∀ x, x ∈ B ↔ x ∈ A ∧ P x := by
  obtain ⟨φ, read⟩ := defined
  obtain ⟨n, ψ, params, lowered⟩ := MembershipFormula.with_parameters φ
  have agrees (x : ConstructiblePoint X) : ψ.eval (domainMemClass X) (Fin.cases x params) ↔ P x := by
    have input : MembershipFormula.attach (![x] : Fin 1 → ConstructiblePoint X) params = Fin.cases x params := by
      change MembershipFormula.attach (Fin.cases x ![]) params = _
      rw [MembershipFormula.attach_cons, MembershipFormula.attach_empty]
    have meaning := (lowered ![x]).trans (read ![x])
    simpa only [class_mem_relation, input, Matrix.cons_val_zero] using meaning
  obtain ⟨B, spec⟩ := class_separation A ψ params
  exact ⟨B, fun x => (spec x).trans (and_congr_right fun _ => agrees x)⟩

private theorem replaces_definable {X : V} (A : ConstructiblePoint X) (R : ConstructiblePoint X → ConstructiblePoint X → Prop)
    (defined : ℒₛₑₜ-relation R) (total : ∀ x, ∃! y, R x y) :
    ∃ B : ConstructiblePoint X, ∀ y, y ∈ B ↔ ∃ x ∈ A, R x y := by
  obtain ⟨φ, read⟩ := defined
  obtain ⟨n, ψ, params, lowered⟩ := MembershipFormula.with_parameters φ
  have agrees (x y : ConstructiblePoint X) : ψ.eval (domainMemClass X) (Fin.cases x (Fin.cases y params)) ↔ R x y := by
    have input : MembershipFormula.attach (![x, y] : Fin 2 → ConstructiblePoint X) params = Fin.cases x (Fin.cases y params) := by
      change MembershipFormula.attach (Fin.cases x (Fin.cases y ![])) params = _
      rw [MembershipFormula.attach_cons, MembershipFormula.attach_cons, MembershipFormula.attach_empty]
    have meaning := (lowered ![x, y]).trans (read ![x, y])
    simpa only [class_mem_relation, input, Matrix.cons_val_zero, Matrix.cons_val_one] using meaning
  obtain ⟨B, spec⟩ := class_replacement A ψ params (fun x => by simpa only [agrees] using total x)
  exact ⟨B, fun y => by simpa only [class_mem_val, agrees] using spec y⟩

/-- The relative constructible class of an arbitrary set models ZF in
every model of ZF. -/
theorem class_zf (X : V) : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  Turing.SetTheory.Graphs.DefinableClosure.models_zf (class_basic X) separates_definable replaces_definable

end Turing.SetTheory.RelativeHierarchy
