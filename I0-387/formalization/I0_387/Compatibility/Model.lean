module
public import I0_387.Compatibility.Axiom
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! Interpret the published ZF separation and replacement schemata with parameters. -/
@[expose] public section
namespace I0_387.Standalone
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic (NamedFormula)
open I0451.Standalone

/-- The first `n` labels name the arguments. The remaining labels name the
finitely many parameters of the Foundation formula. -/
private def schema {n : Nat} (p : SetTheorySemiproposition n) : NamedFormula :=
  let width := n + p.fvSup + 1
  let args (i : Fin n) : SetTheorySemiterm Empty width := .bvar ⟨i, by omega⟩
  let params (i : Nat) : SetTheorySemiterm Empty width :=
    .bvar ⟨if i < p.fvSup then n+i else 0, by split <;> omega⟩
  fromSet (Rew.bind args params ▹ p) Fin.val width

variable {V : Type} [SetStructure V]
local notation "E" => (fun x y : V => x ∈ y)

private theorem schema_eval {n : Nat} (p : SetTheorySemiproposition n) (s : Nat → V) :
    eval E s (schema p) ↔ p.Eval (fun i => s i.val) (fun j => s (n+j)) := by
  unfold schema
  rw [fromSet_eval _ _ _ (by intro i; unfold binderLabel; omega), Semiformula.eval_rew]
  simp only [Function.comp_def, Rew.bind_bvar, Rew.bind_fvar, Semiterm.val_bvar]
  apply Semiformula.eval_iff_of_funEqOn
  intro i hi
  simp [Semiformula.lt_fvSup_of_fvar? hi]

theorem zf_of_model [Nonempty V] (M : Model (fun x y : V => x ∈ y)) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  constructor
  rintro σ ((base | sep) | repl)
  · cases base with
    | equality _ h => exact Theory.models V (𝗘𝗤 ℒₛₑₜ) h
    | empty_set => simpa [models_iff,isEmpty,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def] using M.empty
    | extensionality =>
      simp [models_iff]
      intro x y
      exact ⟨fun eq z => eq ▸ Iff.rfl, M.extensionality x y⟩
    | pairing => simpa [models_iff] using M.pairing
    | union => simpa [models_iff] using M.union
    | power_set =>
      simp [models_iff]
      intro a
      obtain ⟨z, meaning⟩ := M.power a
      exact ⟨z, fun q => (meaning q).trans Iff.rfl⟩
    | infinity =>
      simpa [models_iff,isEmpty,isSucc,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def] using M.infinity
    | foundation =>
      simp [models_iff,isNonempty,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def]
      intro a w wa
      obtain ⟨x, belongs, well⟩ := M.foundation a ⟨w,wa⟩
      exact ⟨x,belongs,fun y ya yx => well y yx ya⟩
  · cases sep with
    | separation φ =>
      simp [models_iff, Axiom.separationSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def]
      intro s A
      let env := fun i => s (i-1)
      have read (x : V) : eval E (assign env 0 x) (schema φ) ↔ φ.Eval (fun _ => x) s := by
        rw [schema_eval]
        have args : (fun i : Fin 1 => assign env 0 x i.val) = fun _ => x := by
          funext i; rw [Subsingleton.elim i 0]; rfl
        rw [args]
        simp [assign, env, Nat.add_comm]
      simpa only [read] using M.separation (schema φ) env 0 A
  · cases repl with
    | replacement φ =>
      simp [models_iff, Axiom.replacementSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def]
      intro s total A
      let env := fun i => s (i-2)
      have read (x y : V) : eval E (assign (assign env 0 x) 1 y) (schema φ) ↔
          φ.Eval (x :> fun _ : Fin 1 => y) s := by
        rw [schema_eval]
        have args : (fun i : Fin 2 => assign (assign env 0 x) 1 y i.val) = x :> fun _ : Fin 1 => y := by
          funext i
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
        rw [args]
        simp [assign, env, Nat.add_comm]
      have h := M.replacement (schema φ) env 0 1 (by simpa only [read, ExistsUnique] using total) A
      simpa only [read] using h

private def toSet {n : Nat} (terms : Nat → SetTheorySemiterm V n) :
    NamedFormula → Semiformula ℒₛₑₜ V n
  | .truth => ⊤
  | .falsity => ⊥
  | .mem a b => .rel .mem ![terms a, terms b]
  | .equal a b => .rel .eq ![terms a, terms b]
  | .imp a b => toSet terms a 🡒 toSet terms b
  | .all a b => ∀¹ toSet (fun i => if i = a then #0 else Rew.bShift (terms i)) b

private theorem toSet_eval {n : Nat} (terms : Nat → SetTheorySemiterm V n) (v : Fin n → V) (p : NamedFormula) :
    (toSet terms p).Eval v id ↔ eval E (fun i => (terms i).val v id) p := by
  induction p generalizing n with
  | truth | falsity => rfl
  | mem a b | equal a b =>
    simp [toSet, eval, Semiformula.eval_rel, Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const]
    rfl
  | imp a b ha hb => simp [toSet, eval, ha, hb]
  | all a p ih =>
    simp only [toSet, eval, Semiformula.eval_all]
    refine forall_congr' fun y => ?_
    rw [ih]
    have values : (fun i => (if i = a then (#0 : SetTheorySemiterm V (n+1)) else Rew.bShift (terms i)).val (y :> v) id) =
        assign (fun i => (terms i).val v id) a y := by
      funext i
      by_cases h : i = a <;> simp [assign, h]
    rw [values]
    rfl

private theorem separation_def (p : NamedFormula) (s : Nat → V) (label : Nat) :
    ℒₛₑₜ-predicate (fun x => eval (fun u v : V => u ∈ v) (assign s label x) p) := by
  let terms (i : Nat) : SetTheorySemiterm V 1 :=
    if i = label then #0 else &(s i)
  refine ⟨toSet terms p, fun env => ?_⟩
  have values : (fun i => (terms i).val env id) = assign s label (env 0) := by
    funext i
    by_cases eq : i = label <;> simp [terms,assign,eq]
  rw [toSet_eval, values]

private theorem replacement_def (p : NamedFormula) (s : Nat → V) (a b : Nat) :
    ℒₛₑₜ-relation (fun x y => eval (fun u v : V => u ∈ v) (assign (assign s a x) b y) p) := by
  let terms (i : Nat) : SetTheorySemiterm V 2 :=
    if i = b then #1 else if i = a then #0 else &(s i)
  refine ⟨toSet terms p, fun env => ?_⟩
  have values : (fun i => (terms i).val env id) = assign (assign s a (env 0)) b (env 1) := by
    funext i
    by_cases eqB : i = b
    · simp only [terms, assign, eqB, ite_true, Semiterm.val_bvar]
    · by_cases eqA : i = a
      · subst i
        simp [terms,assign,eqB]
      · simp [terms,assign,eqB,eqA]
  rw [toSet_eval, values]

theorem model_of_zf [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    Model (fun x y : V => x ∈ y) := by
  constructor
  · exact ⟨∅, by simp⟩
  · exact fun _ _ => mem_ext_iff.mpr
  · exact fun a b => ⟨{a,b}, by simp⟩
  · exact fun a => ⟨⋃ˢ a, fun _ => mem_sUnion_iff⟩
  · exact fun a => ⟨℘ a, fun _ => mem_power_iff⟩
  · refine ⟨ω, ?_, ?_⟩
    · intro z noMember
      have eq : z = (∅ : V) := mem_ext_iff.mpr fun x => iff_of_false (noMember x) (by simp)
      exact eq.symm ▸ empty_mem_ω
    · intro a aIn b spec
      have eq : b = succ a := mem_ext_iff.mpr fun x => (spec x).trans mem_succ_iff.symm
      exact eq.symm ▸ ω_succ_closed aIn
  · intro a nonempty
    let : IsNonempty a := ⟨nonempty⟩
    obtain ⟨x, hx, hm⟩ := FFL.FirstOrder.SetTheory.foundation a
    exact ⟨x, hx, fun y hy hya => hm y hya hy⟩
  · intro p s label A
    exact separation_exists A _ (separation_def p s label)
  · intro p s a b R total A
    exact replacement_rel_exists A R (by simpa only [ExistsUnique] using total) (replacement_def p s a b)

theorem choice_iff [Nonempty V] :
    Choice (fun x y : V => x ∈ y) ↔ V↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  simp [Choice, Axiom.choice, models_iff, isNonempty, ExistsUnique,
    Rew.q_subst, Matrix.comp_vecCons', Function.comp_def, and_imp, and_assoc]
  constructor
  · intro selects F nonempty disjoint
    exact selects F nonempty (fun A B aF bF x xA xB => disjoint A aF B bF x xA xB)
  · intro selects F nonempty disjoint
    exact selects F nonempty (fun A aF B bF x xA xB => disjoint A B aF bF x xA xB)

end I0_387.Standalone
