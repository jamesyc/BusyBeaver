module
public import I0469.SourceWellFounded
public import I0469.SetTheoryClosure

@[expose] public section
namespace PalomarI0469.SourceBase
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

def wfFormula : SetTheorySemisentence 1 :=
  “a. ∃ T, !IsTransitive.dfn T ∧ a ∈ T ∧
    (∀ A, A ⊆ T → (∃ x, x ∈ A) → ∃ x ∈ A, ∀ y ∈ A, y ∉ x)”

theorem wfFormula_eval (x : V) : wfFormula.Evalb ![x] ↔ HereditarilyRegular x := by
  simp [wfFormula, HereditarilyRegular, Regular, IsTransitive.defined.iff, isSubsetOf, subset_def]

def guard {ξ : Type} {n : Nat} (i : Fin n) : SetTheorySemiformula ξ n :=
  (Rew.embSubsts (fun _ : Fin 1 => Semiterm.bvar i)) ▹ wfFormula

theorem guard_eval {ξ : Type} {n : Nat} (i : Fin n) (b : Fin n → V) (f : ξ → V) :
    (guard i : SetTheorySemiformula ξ n).Eval b f ↔ HereditarilyRegular (b i) := by
  simpa [guard, Function.comp_def, Matrix.vec_single_eq_const] using wfFormula_eval (b i)

def liftTerm {n : Nat} : SetTheorySemiterm (WellFoundedPart V) n → SetTheorySemiterm V n
  | .bvar k => .bvar k
  | .fvar x => .fvar x.val
  | .func e _ => Empty.elim e

private theorem liftTerm_value {n : Nat} (term : SetTheorySemiterm (WellFoundedPart V) n)
    (bounds : Fin n → WellFoundedPart V) :
    (liftTerm term).val (fun k => (bounds k).val) id = (term.val bounds id).val := by
  cases term with
  | bvar _ | fvar _ => rfl
  | func e _ => exact e.elim

private theorem liftRelation_value {n k : Nat} (r : Language.Set.Rel k)
    (terms : Fin k → SetTheorySemiterm (WellFoundedPart V) n) (b : Fin n → WellFoundedPart V) :
    Tarski.Structure.rel (L := ℒₛₑₜ) r (fun i => (liftTerm (terms i)).val (fun j => (b j).val) id) ↔
      Tarski.Structure.rel (L := ℒₛₑₜ) r (fun i => (terms i).val b id) := by
  cases r with
  | eq =>
    change (liftTerm (terms 0)).val _ id = (liftTerm (terms 1)).val _ id ↔ _ = _
    exact (by simp only [liftTerm_value, Subtype.ext_iff])
  | mem =>
    change (liftTerm (terms 0)).val _ id ∈ (liftTerm (terms 1)).val _ id ↔ _ ∈ _
    simp only [liftTerm_value] <;> rfl

/-- Interpret a formula from the well-founded part in the ambient model,
restricting its quantifiers to the definable hereditary class. -/
def relativizeWF {n : Nat} : SetTheorySemiformula (WellFoundedPart V) n → SetTheorySemiformula V n
  | .verum => .verum
  | .falsum => .falsum
  | .rel r terms => .rel r (fun i => liftTerm (terms i))
  | .nrel r terms => .nrel r (fun i => liftTerm (terms i))
  | .and p q => .and (relativizeWF p) (relativizeWF q)
  | .or p q => .or (relativizeWF p) (relativizeWF q)
  | .all q => .all (guard 0 🡒 relativizeWF q)
  | .exs q => .exs (guard 0 ⋏ relativizeWF q)

private theorem bound_extend {n : Nat} (x : WellFoundedPart V) (b : Fin n → WellFoundedPart V) :
    (fun i => ((x :> b) i).val) = x.val :> (fun i => (b i).val) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem relativizeWF_eval {n : Nat} (p : SetTheorySemiformula (WellFoundedPart V) n)
    (b : Fin n → WellFoundedPart V) :
    (relativizeWF p).Eval (fun i => (b i).val) id ↔ p.Eval b id := by
  induction p with
  | verum | falsum => rfl
  | rel r terms => exact liftRelation_value r terms b
  | nrel r terms => exact not_congr (liftRelation_value r terms b)
  | and a c ha hc => exact and_congr (ha b) (hc b)
  | or a c ha hc => exact or_congr (ha b) (hc b)
  | all body ih =>
    change (∀ x : V, (guard 0 🡒 relativizeWF body).Eval (x :> fun i => (b i).val) id) ↔
      ∀ x : WellFoundedPart V, body.Eval (x :> b) id
    simp only [LogicalConnective.HomClass.map_imply, guard_eval, Matrix.cons_val_zero]
    constructor
    · intro h x
      exact (ih (x :> b)).mp (by simpa only [bound_extend] using h x.val x.property)
    · intro h x hx
      exact (by simpa only [bound_extend] using (ih (⟨x, hx⟩ :> b)).mpr (h ⟨x, hx⟩))
  | exs body ih =>
    change (∃ x : V, (guard 0 ⋏ relativizeWF body).Eval (x :> fun i => (b i).val) id) ↔
      ∃ x : WellFoundedPart V, body.Eval (x :> b) id
    simp only [LogicalConnective.HomClass.map_and, guard_eval, Matrix.cons_val_zero]
    constructor
    · rintro ⟨x, hx, proof⟩
      exact ⟨⟨x, hx⟩, (ih _).mp (by simpa only [bound_extend] using proof)⟩
    · rintro ⟨x, proof⟩
      exact ⟨x.val, x.property, by simpa only [bound_extend] using (ih _).mpr proof⟩

private theorem values_one (x : WellFoundedPart V) : (fun i => (![x] i).val) = ![x.val] := by
  funext i
  have only : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

private theorem values_two (x y : WellFoundedPart V) : (fun i => (![x, y] i).val) = ![x.val, y.val] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

private theorem liftPredicate (P : WellFoundedPart V → Prop) (definition : ℒₛₑₜ-predicate P) :
    ℒₛₑₜ-predicate fun x : V => ∃ hx : HereditarilyRegular x, P ⟨x, hx⟩ := by
  obtain ⟨φ, defined⟩ := definition
  refine ⟨guard 0 ⋏ relativizeWF φ, fun v => ?_⟩
  rw [Matrix.fun_eq_vec_one v]
  simp only [LogicalConnective.HomClass.map_and, guard_eval, Matrix.cons_val_zero]
  constructor
  · rintro ⟨h, sat⟩
    exact ⟨h, (defined ![⟨v 0, h⟩]).mp ((relativizeWF_eval φ ![⟨v 0, h⟩]).mp
      (by simpa only [values_one] using sat))⟩
  · rintro ⟨h, holds⟩
    exact ⟨h, by simpa only [values_one] using (relativizeWF_eval φ ![⟨v 0, h⟩]).mpr ((defined _).mpr holds)⟩

private theorem liftRelation (R : WellFoundedPart V → WellFoundedPart V → Prop)
    (definition : ℒₛₑₜ-relation R) :
    ℒₛₑₜ-relation fun x y : V =>
      ∃ hx : HereditarilyRegular x, ∃ hy : HereditarilyRegular y, R ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨φ, defined⟩ := definition
  refine ⟨guard 0 ⋏ guard 1 ⋏ relativizeWF φ, fun v => ?_⟩
  rw [Matrix.fun_eq_vec_two v]
  simp only [LogicalConnective.HomClass.map_and, guard_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hx, hy, sat⟩
    exact ⟨hx, hy, (defined ![⟨v 0, hx⟩, ⟨v 1, hy⟩]).mp
      ((relativizeWF_eval φ ![⟨v 0, hx⟩, ⟨v 1, hy⟩]).mp (by simpa only [values_two] using sat))⟩
  · rintro ⟨hx, hy, holds⟩
    exact ⟨hx, hy, by
      simpa only [values_two] using (relativizeWF_eval φ ![⟨v 0, hx⟩, ⟨v 1, hy⟩]).mpr ((defined _).mpr holds)⟩

namespace BareModel

variable [Nonempty V] (model : BareModel V)
include model

theorem wf_separate (A : WellFoundedPart V) (P : WellFoundedPart V → Prop) (defP : ℒₛₑₜ-predicate P) :
    ∃ B : WellFoundedPart V, ∀ y, y ∈ B ↔ y ∈ A ∧ P y := by
  obtain ⟨B, spec⟩ := model.separate A.val _ (liftPredicate P defP)
  refine ⟨⟨B, hereditary_subset model (fun y hy => ((spec y).mp hy).1) A.property⟩, fun y => ?_⟩
  exact (spec y.val).trans ⟨fun ⟨inside, _, holds⟩ => ⟨inside, holds⟩,
    fun ⟨inside, holds⟩ => ⟨inside, y.property, holds⟩⟩

theorem wf_replace (A : WellFoundedPart V) (R : WellFoundedPart V → WellFoundedPart V → Prop)
    (defR : ℒₛₑₜ-relation R) (total : ∀ x, ∃! y, R x y) :
    ∃ B : WellFoundedPart V, ∀ y, y ∈ B ↔ ∃ x ∈ A, R x y := by
  let S (x y : V) := ∃ hx : HereditarilyRegular x, ∃ hy : HereditarilyRegular y, R ⟨x, hx⟩ ⟨y, hy⟩
  have defS : ℒₛₑₜ-relation S := liftRelation R defR
  let restricted (x y : V) := x ∈ A.val ∧ S x y
  have defRestricted : ℒₛₑₜ-relation restricted := by unfold restricted; definability
  obtain ⟨B, collects, witnessed⟩ := model.collection restricted defRestricted A.val
  have hB : HereditarilyRegular B := hereditary_intro model fun y hy => by
    obtain ⟨_, _, _, regular, _⟩ := witnessed y hy
    exact regular
  refine ⟨⟨B, hB⟩, fun y => ⟨?_, ?_⟩⟩
  · intro member
    obtain ⟨x, inA, hx, _, holds⟩ := witnessed y.val member
    exact ⟨⟨x, hx⟩, inA, holds⟩
  · rintro ⟨x, inA, holds⟩
    obtain ⟨z, inB, _, _, hz, atZ⟩ := collects x.val inA ⟨y.val, inA, x.property, y.property, holds⟩
    change y.val ∈ B
    exact congrArg Subtype.val ((total x).unique (y₁ := ⟨z, hz⟩) atZ holds) ▸ inB

/-- Relativizing formulas to the hereditary class transfers both schemata. -/
theorem wf_zf [Nonempty (WellFoundedPart V)] :
    (WellFoundedPart V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  SetTheoryClosure.models_zf model.wf_basic model.wf_separate model.wf_replace

end BareModel

end PalomarI0469.SourceBase
