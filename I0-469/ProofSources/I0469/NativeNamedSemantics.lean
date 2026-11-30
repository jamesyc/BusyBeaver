module
public import I0469.NativeNamedClosure

public section
namespace PalomarI0469.NativeNamed

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic (NamedFormula assign)
open I0451.Logic.NamedFormula (toSet closeOver closedSentence closedSentence_emb)
open I0451.Logic.SetSyntax (translate bindTerms bindTerms_values)

variable {M : Type} [Tarski.Structure ℒₛₑₜ M]

/-- Read a named formula in any Tarski structure, including the
structures used by the equality-free completeness theorem. -/
@[expose] def Holds : NamedFormula → (Nat → M) → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .mem a b, values => Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.mem ![values a, values b]
  | .equal a b, values => Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.eq ![values a, values b]
  | .imp a b, values => Holds a values → Holds b values
  | .all x p, values => ∀ y, Holds p (assign values x y)

theorem eval_named {ξ : Type} {n : Nat} (p : NamedFormula) (terms : Nat → SetTheorySemiterm ξ n)
    (b : Fin n → M) (s : ξ → M) :
    (p.toSet terms).Eval b s ↔ Holds p (fun i => (terms i).val b s) := by
  induction p generalizing n with
  | truth => simp [toSet, Holds]
  | falsity => simp [toSet, Holds]
  | mem a b | equal a b =>
    simp [toSet, Holds, Semiformula.eval_rel', Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  | imp a b ha hb =>
    simp [toSet, Holds, ha terms b, hb terms b]
  | all x p hp =>
    simp only [toSet, Holds, Semiformula.eval_all]
    apply forall_congr' fun y => ?_
    exact (hp (bindTerms terms x) (y :> b)).trans
      (Iff.of_eq (congrArg (Holds p) (bindTerms_values terms x b s y)))

private theorem opening (p : NamedFormula) (labels : List Nat) (s : Nat → M) :
    Holds (p.closeOver labels) s → Holds p s := by
  induction labels with
  | nil => exact id
  | cons a labels ih =>
    intro before
    simp only [closeOver, List.foldr_cons, Holds] at before
    have unchanged : assign s a (s a) = s := funext fun i => by
      by_cases eq : i = a <;> simp [assign, eq]
    have h := before (s a)
    rw [unchanged] at h
    exact ih h

private theorem closing (p : NamedFormula) (labels : List Nat) (h : ∀ s : Nat → M, Holds p s) :
    ∀ s : Nat → M, Holds (p.closeOver labels) s := by
  induction labels with
  | nil => exact h
  | cons a labels ih =>
    simpa only [closeOver, List.foldr_cons, Holds] using fun (s : Nat → M) (y : M) => ih (assign s a y)

theorem closure_models_iff [Nonempty M] (p : NamedFormula) :
    M↓[ℒₛₑₜ] ⊧ p.closedSentence ↔ ∀ s : Nat → M, Holds p s := by
  have read (s : Nat → M) : M↓[ℒₛₑₜ] ⊧ p.closedSentence ↔ Holds (p.closeOver p.labels) s := by
    have value := eval_named (p.closeOver p.labels) Semiterm.fvar (![] : Fin 0 → M) s
    rw [← p.closedSentence_emb, Semiformula.eval_emb] at value
    simpa only [models_iff, Semiformula.Realize, Semiterm.val_fvar] using value
  exact ⟨fun h s => opening p p.labels s ((read s).mp h),
    fun h => (read fun _ => Classical.arbitrary M).mpr (closing p p.labels h _)⟩

theorem named_toSet {ξ : Type} {n : Nat} (f : NativeFormula.Formula) (terms : Nat → SetTheorySemiterm ξ n) :
    (NativeFormula.named f).toSet terms = translate terms f := by
  induction f generalizing n with
  | truth | mem | equal => rfl
  | imp a b ha hb => simp only [NativeFormula.named, toSet, translate, ha, hb]
  | all x p hp => simp only [NativeFormula.named, toSet, translate, hp] <;> rfl

theorem native_closure_models_iff [Nonempty M] (n : Nat) :
    M↓[ℒₛₑₜ] ⊧ NativeTheory.closedFormula n ↔
      M↓[ℒₛₑₜ] ⊧ (NativeFormula.named (NativeFormula.decode n)).closedSentence := by
  rw [closure_models_iff]
  simp only [NativeTheory.closedFormula, models_iff, Semiformula.eval_univCl]
  apply forall_congr' fun s => ?_
  rw [← named_toSet]
  exact eval_named _ _ _ s

end PalomarI0469.NativeNamed
