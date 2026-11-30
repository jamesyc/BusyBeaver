module
public import I0469.NativeNamedSemantics

public section
namespace PalomarI0469.NativeInternalLogic

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic (NamedFormula)
open NativeNamed (Holds closure_models_iff native_closure_models_iff proves_named_closure)
open ZF207.CKernel.Generic

local notation "N" => namedLogic (V := Nat)
local notation "K" => ZF207.CKernel.Generic.EqLogic.toLogic (namedLogic (V := Nat))
attribute [local irreducible] ExtraOutput.choiceCode ExtraOutput.rankCode

/-- Every literal derivation supplies the corresponding universally
closed sentence in the decidable search presentation. -/
theorem searched_proves_native_closure {n : Nat} (proof : ProofWords.Derives n) :
    searchedTheory ⊢ NativeTheory.closedFormula n := by
  let p := NativeFormula.named (NativeFormula.decode n)
  have recoded : (K).Prov p.code := (namedLogic_prov p.code).mpr (by
    rw [NativeFormula.decode_named_code]
    exact (ArithmeticDerivation.derives_nat n).mpr proof)
  have closes := Theory.Proof.sound (proves_named_closure p recoded)
  apply Theory.Proof.complete
  apply consequence_iff'.mpr
  intro M _ _ _
  exact (native_closure_models_iff (M := M) n).mpr (consequence_iff'.mp closes M)

private def atomName (r : Language.Set.Rel 2) (a b : Nat) : NamedFormula :=
  match r with
  | .eq => .equal a b
  | .mem => .mem a b

private theorem atom_left (r : Language.Set.Rel 2) (a b x : Nat) :
    (K).Prov ((K).imp ((N).E a b) ((K).imp (atomName r a x).code (atomName r b x).code)) := by
  cases r with
  | mem => exact namedLogic_mem_left a b x
  | eq =>
    have same : (K).Ctx [(N).E a b] ((N).E a b) := .head
    exact (.mp same (.thm ((N).eLeftIff trivial trivial trivial)) :
      (K).Ctx [(N).E a b] ((K).iff ((N).E a x) ((N).E b x))).andLeft.deduction.empty

private theorem atom_right (r : Language.Set.Rel 2) (a b x : Nat) :
    (K).Prov ((K).imp ((N).E a b) ((K).imp (atomName r x a).code (atomName r x b).code)) := by
  cases r with
  | mem => exact namedLogic_mem_right a b x
  | eq =>
    have same : (K).Ctx [(N).E a b] ((N).E a b) := .head
    exact (.mp same (.thm ((N).eRightIff trivial trivial trivial)) :
      (K).Ctx [(N).E a b] ((K).iff ((N).E x a) ((N).E x b))).andLeft.deduction.empty

private def respectEq (r : Language.Set.Rel 2) : NamedFormula :=
  .imp (.equal 0 2) (.imp (.equal 1 3) (.imp (atomName r 0 1) (atomName r 2 3)))

private theorem respectEq_proof (r : Language.Set.Rel 2) : (K).Prov (respectEq r).code := by
  have ctx : (K).Ctx [(atomName r 0 1).code, (N).E 1 3, (N).E 0 2] (atomName r 2 3).code := by
    have left : (K).Ctx [(atomName r 0 1).code, (N).E 1 3, (N).E 0 2] (atomName r 2 1).code :=
      .mp .head (.mp (.hyp (by simp)) (.thm (atom_left r 0 2 1)))
    exact .mp left (.mp (.hyp (by simp)) (.thm (atom_right r 1 3 2)))
  exact ctx.deduction.deduction.deduction.empty

section Models

variable (M : Type) [Nonempty M] [Tarski.Structure ℒₛₑₜ M] [M↓[ℒₛₑₜ] ⊧* searchedTheory]

private theorem holds_of_named_proof (p : NamedFormula) (proof : (K).Prov p.code) :
    ∀ s : Nat → M, Holds p s :=
  (closure_models_iff (M := M) p).mp (consequence_iff'.mp
    (Theory.Proof.sound (proves_named_closure p proof)) M)

private def pairVal (r : Language.Set.Rel 2) (x y : M) : Prop :=
  Tarski.Structure.rel (L := ℒₛₑₜ) r ![x, y]

private theorem pairEq (x y : M) :
    (Semiformula.Operator.Eq.eq (L := ℒₛₑₜ)).val ![x, y] ↔ pairVal M .eq x y := by
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
    Semiformula.eval_rel', pairVal, Function.comp_def, Semiterm.val_bvar] <;> rfl

private theorem eval_respects (r : Language.Set.Rel 2) (a b c d : M) :
    pairVal M .eq a c → pairVal M .eq b d → pairVal M r a b → pairVal M r c d := by
  let s (n : Nat) := (![a, b, c, d] : Fin 4 → M) ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  have seen := holds_of_named_proof M (respectEq r) (respectEq_proof r) s
  cases r <;> simpa [respectEq, atomName, Holds, s, pairVal] using seen

private theorem models_relExt (r : Language.Set.Rel 2) :
    M↓[ℒₛₑₜ] ⊧ Theory.Eq.relExt r := by
  have reading : M↓[ℒₛₑₜ] ⊧ Theory.Eq.relExt r ↔
      ∀ e : Fin 4 → M, (pairVal M .eq (e 0) (e 2) ∧ pairVal M .eq (e 1) (e 3)) →
        pairVal M r (e 0) (e 1) → pairVal M r (e 2) (e 3) := by
    simp [Theory.Eq.relExt, models_iff, Semiformula.Realize, Semiformula.eval_rel', pairVal,
      Matrix.fun_eq_vec_two, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def] <;> rfl
  exact reading.mpr fun e both => eval_respects M r _ _ _ _ both.1 both.2

theorem searched_models_equality : M↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := by
  constructor
  intro σ clause
  cases clause with
  | refl =>
    have reflexive (a : M) : pairVal M .eq a a := by
      simpa only [Holds, pairVal] using holds_of_named_proof M (.equal 0 0) (namedLogic_refl 0) (fun _ => a)
    simpa [Theory.Eq.refl, models_iff, pairEq M] using reflexive
  | symm =>
    have symmetry (a b : M) : pairVal M .eq a b → pairVal M .eq b a := by
      simpa [Holds, pairVal] using holds_of_named_proof M (.imp (.equal 0 1) (.equal 1 0)) ((N).eSymm 0 1 trivial trivial)
        (fun i => if i = 0 then a else b)
    simpa [Theory.Eq.symm, models_iff, pairEq M] using symmetry
  | trans =>
    have transitive (a b c : M) : pairVal M .eq a b → pairVal M .eq b c → pairVal M .eq a c := by
      simpa [Holds, pairVal] using holds_of_named_proof M (.imp (.equal 0 1) (.imp (.equal 1 2) (.equal 0 2)))
        ((N).eTrans 0 1 2 trivial trivial trivial) (fun i => if i = 0 then a else if i = 1 then b else c)
    simpa [Theory.Eq.trans, models_iff, pairEq M] using transitive
  | funcExt f => exact nomatch f
  | relExt r =>
    cases r with
    | eq => exact models_relExt M .eq
    | mem => exact models_relExt M .mem

end Models

/-- The source theory and the effective search presentation derive the
same closed set-theoretic sentences. -/
theorem native_weaker_than_searched : NativeTheory.theory ⪯ searchedTheory :=
  WeakerThan.ofAxm! fun h => by
    rcases h with equality | source
    · exact Theory.Proof.complete (consequence_iff'.mpr fun M _ _ _ =>
        (searched_models_equality M).models _ equality)
    · cases source with
      | irrefl => exact searched_proves_irreflexivity
      | choice => exact searched_proves_native_closure .choice
      | rank => exact searched_proves_native_closure .rank
      | head a b c x f member => exact searched_proves_native_closure (.head a b c x f member)
      | bundle a b c left right => exact searched_proves_native_closure (.bundle a b c left right)

theorem searched_consistency_iff_native :
    Consistent searchedTheory ↔ Consistent NativeTheory.theory := by
  rw [consistent_iff_unprovable_bot, consistent_iff_unprovable_bot]
  exact ⟨fun no proof => no (native_weaker_than_searched.subset proof),
    fun no proof => no (searched_weaker_than_native.subset proof)⟩

end PalomarI0469.NativeInternalLogic
