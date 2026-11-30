module
public import I0469.NativeNamedLowering
public import I0469.NativeNamedFormula
public import I0451.Logic.Tait.Alpha

public section
namespace PalomarI0469.NativeNamed

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization I0451.Logic.Tait
open I0451.Logic (NamedFormula assign)
open I0451.Logic.NamedFormula (toSet labels closeOver closedSentence closedSentence_emb relabel termLabel)
open NativeInternalLogic (namedLogic namedLogic_prov)
open ZF207.CKernel.Generic

local notation "K" => ZF207.CKernel.Generic.EqLogic.toLogic (namedLogic (V := Nat))

private theorem close_proof (p : NamedFormula) (vars : List Nat) (proof : (K).Prov p.code) :
    (K).Prov (p.closeOver vars).code := by
  induction vars with
  | nil => exact proof
  | cons x vars ih => exact (K).gen x ih

private theorem bound_of_label {x : Nat} {vars : List Nat} (present : x ∈ vars) :
    x ≤ vars.foldr max 0 := by
  induction vars with
  | nil => simp at present
  | cons y ys ih =>
    rcases List.mem_cons.mp present with rfl | rest
    · exact le_max_left _ _
    · exact (ih rest).trans (le_max_right _ _)

private theorem shift_names (p : NamedFormula) (names : Nat → Nat) (offset d : Nat) (s : Nat → Nat) :
    p.relabel (fun i => names (offset + i)) d s = p.relabel names (offset + d) s := by
  induction p generalizing d s with
  | imp a b ha hb => simp only [relabel, ha, hb]
  | all a p hp => simp only [relabel, hp, Nat.add_assoc]
  | _ => rfl

private theorem standard_start (q d : Nat) (formed : IsUFormula ℒₛₑₜ q) :
    (K).Prov ((K).iff (π₁ (tr ⟪0, 0, 0, 0⟫ q)) (π₁ (tr ⟪0, d, 0, 1⟫ q))) := by
  let L := NativeInternalLogic.nativeLogic (V := Nat)
  have free : EnvFree (0 : Nat) 0 0 d 1 := by intro i hi; simp at hi
  have legal : EnvNotRes (0 : Nat) := by intro i hi; simp at hi
  have derives := (tr_alpha L formed 0 0 d 0 0 1 (by simp) free legal).1
  exact (NativeInternalLogic.namedLogic_prov _).mpr
    ((NativeInternalLogic.nativeLogic_pr _).mp derives)

attribute [local irreducible] tr chiS

/-- Close any named native proof and feed its sentence back to the
effective search presentation through the exact Tait compiler. -/
theorem closed_sentence_compiles (f : NamedFormula) (proof : (K).Prov f.code) :
    ArithmeticDerivation.Derivable (ArithmeticRecode.recode (chiS 0 (⌜f.closedSentence⌝ : Nat))) := by
  let p := f.closeOver f.labels
  let term : Nat → SyntacticTerm ℒₛₑₜ := Semiterm.fvar
  let bound := p.labels.foldr max 0 + 1
  let names (i : Nat) := xlab (1 : Nat) (bound + i)
  have injective : Function.Injective names := by
    intro a b same
    have h := (xlab_inj.mp same).2
    omega
  have fresh (i : Nat) : names i ∉ p.labels := by
    intro used
    have smaller := bound_of_label used
    have larger : bound + i < names i := lt_xlab 1 (bound + i)
    dsimp [bound] at larger
    omega
  have standardized := standardize_provable p names 0 injective fresh
  rw [p.standardize_eq_relabel names 0 fresh, shift_names, Nat.add_zero] at standardized
  have ready := (Logic.Ctx.iffMp (.thm standardized) (.thm (close_proof f f.labels proof))).empty
  have agrees : p.relabel (xlab 1) bound id =
      p.relabel (xlab 1) bound (termLabel 0 0 ∘ term) :=
    p.relabel_free_congr (fun i used => (f.closed_names i used).elim)
  rw [agrees] at ready
  have translated := (Logic.Ctx.iffMpr (.thm (lowering p term 0 0 bound 1)) (.thm ready)).empty
  have formed := (Semiformula.quote_isSemiformula (V := Nat) (p.toSet term)).isUFormula
  apply (namedLogic_prov _).mp
  rw [Sentence.quote_def, f.closedSentence_emb, chiS]
  exact (Logic.Ctx.iffMpr (.thm (standard_start _ bound formed)) (.thm translated)).empty

theorem proves_named_closure (p : NamedFormula) (proof : (K).Prov p.code) :
    NativeInternalLogic.searchedTheory ⊢ p.closedSentence :=
  NativeInternalLogic.searched_theorem_of_compiled (closed_sentence_compiles p proof)

end PalomarI0469.NativeNamed
