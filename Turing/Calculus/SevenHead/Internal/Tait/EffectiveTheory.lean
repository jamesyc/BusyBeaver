module
public import Turing.Calculus.SevenHead.Internal.Tait.Derivation
public import Turing.Arithmetic.Presentation.EnumeratedTheory
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-! The sentences proved by a definable seven-head calculus have a Δ₁ presentation.
Its Foundation refutations and the calculus's own refutations agree in each PA model. -/
@[expose] public section
namespace Turing.Internal.Tait

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Calculus.SevenHead.Generic Turing.Arithmetic.Craig

noncomputable def compiledSentence (D : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “p. ∃ q, !chiSDef q 0 p ∧ !D q”

noncomputable abbrev effectiveTheory (D : 𝚺ᴬ₁.Semisentence 1) :=
  enumeratedTheory (compiledSentence D) ℒₛₑₜ

namespace IntLogic
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)

theorem compiledSentence_iff (p : V) : (compiledSentence L.D).val.Evalb ![p] ↔ L.Pr (chiS 0 p) := by
  simp [compiledSentence, Disj.chiS_defined.iff, Pr]

private theorem translate_conj {p q : V} (left : IsUFormula ℒₛₑₜ p) (right : IsUFormula ℒₛₑₜ q) :
    chiS 0 (p ^⋏ q) = cand (chiS 0 p) (chiS 0 q) := by
  simp [chiS, tr_and left right, posPair]

private theorem and_intro {p q : V} (hp : L.Pr p) (hq : L.Pr q) : L.Pr (cand p q) :=
  (Logic.Ctx.andIntro (S := L.T.toLogic) (Γ := []) (.thm hp) (.thm hq)).empty

private theorem padding_provable (stamp : V) : L.Pr (chiS 0 (qqVerums stamp)) := by
  have top : L.Pr (chiS 0 (^⊤ : V)) := by
    simpa [chiS, tr_verum, posPair, cneg, T, codes] using (L.T.toLogic.identity (1 : V))
  induction stamp using ISigma1.sigma1_succ_induction with
  | zero => simpa using top
  | succ n ih =>
    rw [qqVerums_succ, translate_conj (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula]
    exact and_intro L top ih
  | hP => definability

theorem effective_axiom {p : V} (member : p ∈ (effectiveTheory L.D).Δ₁Class) (offset : V) :
    L.Pr (chiS offset p) := by
  obtain ⟨body, _, stamp, _, rfl, wf, _, closed, accepted⟩ :=
    (Language.paddedAxiom_iff ℒₛₑₜ _ p).mp member
  have padding := (IsSemiformula.qqVerums (n := (0 : V)) stamp).isUFormula (L := ℒₛₑₜ)
  rw [chiS_closed (by simp [wf.isUFormula, padding]) closed offset, translate_conj wf.isUFormula padding]
  exact and_intro L ((L.compiledSentence_iff body).mp
    ((certified_iff _ body).mpr ⟨stamp,accepted⟩)) (L.padding_provable stamp)

theorem effective_refutation_iff : Bootstrapping.Provable (effectiveTheory L.D) (^⊥ : V) ↔ L.Pr 1 := by
  refine ⟨refutation_tr L _ (fun _ ax => L.effective_axiom ax), fun refutation => ?_⟩
  have candidate : L.Pr (chiS 0 (^⊥ : V)) := by
    have h := L.T.mp refutation (L.T.k 1 (L.T.neg 1))
    simpa [chiS, tr_falsum, negPair, cneg, Codes.neg, T, codes] using h
  obtain ⟨stamp,member⟩ := exists_padding (compiledSentence L.D) ℒₛₑₜ
    (p := (^⊥ : V)) (by simp) (by simp) ((L.compiledSentence_iff _).mpr candidate)
  let target := insert (^⊥ : V) (0 : V)
  let axiomCode := (^⊥ : V) ^⋏ qqVerums stamp
  have ctx : IsFormulaSet ℒₛₑₜ target := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy <;> simp_all
  have tail : IsFormula ℒₛₑₜ (qqVerums stamp) := IsSemiformula.qqVerums stamp
  have well : IsFormula ℒₛₑₜ axiomCode := by simp [axiomCode, tail]
  have take : Derivable (effectiveTheory L.D) (insert axiomCode target) :=
    .by_axm (by simp [well,ctx]) axiomCode (by simp) member
  apply (Derivable.cut axiomCode take ?_).toProvable
  rw [show Bootstrapping.neg ℒₛₑₜ axiomCode = (^⊤ : V) ^⋎ Bootstrapping.neg ℒₛₑₜ (qqVerums stamp) by
    simp [axiomCode,tail.isUFormula]]
  exact Derivable.or_m (p := ^⊤) (q := Bootstrapping.neg ℒₛₑₜ (qqVerums stamp)) (by simp) (.verum (by simp [IsSemiformula.neg_iff.mpr tail,ctx]) (by simp))

/-- An external theorem compiles even when the calculus runs over a nonstandard model. -/
theorem compile_theorem {σ : Sentence ℒₛₑₜ} (proof : (effectiveTheory L.D) ⊢ σ) :
    L.Pr (chiS 0 (⌜σ⌝ : V)) := by
  obtain ⟨d, checked⟩ := internalize_provability (V := V) proof
  have result := derivation_tr L _ (fun _ ax => L.effective_axiom ax) (d+d) checked.2 d
    (by simp) le_rfl le_rfl
  rw [checked.1] at result
  apply L.T.mp result
  apply seqC_elim L
  intro p present
  obtain rfl : p = (⌜σ⌝ : V) := by simpa using present
  rw [chiS_closed (Sentence.quote_isUFormula σ) (Language.shift_sentence ℒₛₑₜ σ) d]
  exact L.T.toLogic.identity _

/-- Over the naturals, a compiled theorem yields a Foundation proof of the original sentence. -/
theorem proves_of_compiled (K : IntLogic Nat) {σ : Sentence ℒₛₑₜ}
    (proof : K.Pr (chiS 0 (⌜σ⌝ : Nat))) : (effectiveTheory K.D) ⊢ σ := by
  obtain ⟨stamp,accepted⟩ := (certified_iff _ _).mp ((K.compiledSentence_iff _).mpr proof)
  exact Language.proves_of_certificate ℒₛₑₜ _ σ stamp accepted

end IntLogic
end Turing.Internal.Tait
