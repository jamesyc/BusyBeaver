/-
Adapted from Turing.Calculus.CGB2.Enumerator.
Copyright (c) 2026 Google LLC. Released under Apache 2.0.
-/
module
public import Turing.Calculus.CGB2.BeforeAX.ProofWords
@[expose] public section

/-! # Completeness of the before-AX numerical enumerator

The parser and exhaustive candidate schedule are unchanged. The proof word
compiler and reset suffix are the versions proved for the four-axiom prefix.
-/

namespace Turing.Calculus.CGB2.BeforeAX
open Turing.Calculus.CGB2
open Turing.Machine.Simulation (Terminates)

variable {E : ExtraAxioms}

private theorem decode_wrap (cmd : CCmd) (tail : Nat) :
    cDecodeStep (cWrapCmd cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift => simp [cDecodeStep, cWrapCmd]
  | mp x => simp [cDecodeStep, cWrapCmd]
  | ax a x y =>
    have h1 : a + 2 ≠ 1 := by omega
    have h2 : a + 2 - 2 = a := by omega
    simp [cDecodeStep, cWrapCmd, h1, h2]

private theorem tailOk_none_of_append {a b : List CCmd} {x y : CMem}
    (first : TailOk E a x y) (second : runCmds E b y = none) :
    runCmds E (a ++ b) x = none := by
  rw [runCmds_append]
  rcases first with stopped | ran
  · rw [stopped]; rfl
  · rw [ran]; exact second

/-- One encoded command executes exactly one command step. This single
commuting-square lemma handles the parser's state-dependent AX operand;
word correctness then needs only induction on the command list. -/
theorem enumStep_encode_cons (cmd : CCmd) (cs : List CCmd) (np : Nat) (m : CMem) :
    enumStep E ⟨np, cEncodeWordAt m.d (cmd :: cs), m⟩ =
      (stepCmd E cmd m).map (fun out => ⟨np, cEncodeWordAt out.d cs, out⟩) := by
  cases cmd with
  | shift =>
    by_cases halt : m.t + m.h = 1 <;>
      simp [enumStep, stepPl, cEncodeWordAt, cConsCmd, decode_wrap, stepCmd, cStepCmd, halt]
  | mp x =>
    by_cases matchHyp : m.h = cI m.t (m.d + x) <;>
      simp [enumStep, stepPl, cEncodeWordAt, cConsCmd, decode_wrap, stepCmd, cStepCmd, matchHyp]
  | ax a x y =>
    by_cases extra : a = m.d + x <;>
      simp [enumStep, stepPl, cEncodeWordAt, cConsCmd, decode_wrap, stepCmd, prepend, cStepCmd, extra]

private theorem terminates_of_word_none (cs : List CCmd) (np : Nat) (m : CMem)
    (hnone : runCmds E cs m = none) :
    Terminates (enumStep E) ⟨np, cEncodeWordAt m.d cs, m⟩ := by
  induction cs generalizing m with
  | nil => simp [runCmds] at hnone
  | cons cmd cs ih =>
    have edge := enumStep_encode_cons (E := E) cmd cs np m
    cases ran : stepCmd E cmd m with
    | none => exact .stop (by simpa only [ran, Option.map_none] using edge)
    | some out =>
      exact .advance (by simpa only [ran, Option.map_some] using edge)
        (ih out (by simpa only [runCmds, ran] using hnone))

private theorem decoded_tail_le (code : Nat) : (cDecodeStep code).2 ≤ code := by
  unfold cDecodeStep
  dsimp only
  by_cases h0 : cFst code = 0
  · rw [ite_eq_left h0]; exact cSnd_le code
  · rw [ite_eq_right h0]
    by_cases h1 : cFst code = 1
    · rw [ite_eq_left h1]; exact Nat.le_trans (cSnd_le (cSnd code)) (cSnd_le code)
    · rw [ite_eq_right h1]
      exact Nat.le_trans (cSnd_le (cSnd (cSnd code))) (Nat.le_trans (cSnd_le (cSnd code))
        (cSnd_le code))

theorem parsedOutput_tail_le (cmd : CCmd) (tail : Nat) (m out : CMem) :
    (parsedOutput cmd tail m out).1 ≤ tail := by
  cases cmd with
  | shift | mp => exact Nat.le_refl _
  | ax a x y =>
    simp only [parsedOutput]
    split
    · exact cSnd_le _
    · exact Nat.le_refl _

private theorem parsed_tail_le {code pl' : Nat} {m m' : CMem}
    (h : stepPl E code m = some (pl', m')) : pl' ≤ code := by
  rw [stepPl_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨out, _, output⟩ := h
  have bound := parsedOutput_tail_le (cDecodeStep code).1 (cDecodeStep code).2 m out
  rw [output] at bound
  exact Nat.le_trans bound (decoded_tail_le code)

private theorem enumStep_fields {st out : CStore} (ran : enumStep E st = some out) :
    out.np = (if st.pl = 0 then st.np + 1 else st.np) ∧
    out.pl ≤ (if st.pl = 0 then cPair 0 st.np else st.pl - 1) := by
  rw [enumStep_eq_map, Option.map_eq_some_iff] at ran
  obtain ⟨⟨pl, mem⟩, step, rfl⟩ := ran
  exact ⟨rfl, parsed_tail_le step⟩

private theorem drain_proof_list (pl np : Nat) (m : CMem) :
    Terminates (enumStep E) ⟨np, pl, m⟩ ∨
    ∃ m' : CMem, (Terminates (enumStep E) ⟨np, 0, m'⟩ →
      Terminates (enumStep E) ⟨np, pl, m⟩) := by
  induction pl using Nat.strongRecOn generalizing m with
  | ind pl ih =>
    cases pl with
    | zero => exact Or.inr ⟨m, id⟩
    | succ pl' =>
      cases hst : enumStep E ⟨np, pl' + 1, m⟩ with
      | none => exact Or.inl (Terminates.stop hst)
      | some st' =>
        have hst_eq : st'.np = np ∧ st'.pl ≤ pl' := by
          simpa only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            using enumStep_fields hst
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hst_eq
        rcases hst_eq with ⟨rfl, hle⟩
        rcases ih pl1 (by omega) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (Terminates.advance hst ht)
        · exact Or.inr ⟨m', fun h => Terminates.advance hst (hrec h)⟩

private theorem reaches_or_halts (target : Nat) (htgt : 2 ≤ target) :
    EnumeratorHalts E ∨
    ∃ m₀ : CMem, (Terminates (enumStep E) ⟨target, 0, m₀⟩ → EnumeratorHalts E) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htgt
  induction d with
  | zero => exact Or.inr ⟨⟨0, 0, 0, 0⟩, id⟩
  | succ d ih =>
    rcases ih (by omega) with hhalt | ⟨m₀, hto⟩
    · exact Or.inl hhalt
    · cases hst : enumStep E ⟨2 + d, 0, m₀⟩ with
      | none => exact Or.inl (hto (Terminates.stop hst))
      | some st' =>
        have hnp : st'.np = 2 + (d + 1) := by
          simpa only [↓reduceIte, Nat.add_assoc] using (enumStep_fields hst).1
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hnp
        subst hnp
        rcases drain_proof_list pl1 (2 + (d + 1)) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (hto (Terminates.advance hst ht))
        · exact Or.inr ⟨m', fun h => hto (Terminates.advance hst (hrec h))⟩


/-- Every refutation is eventually found by the exact modified numerical
enumerator. Only the first-axiom noncollision used by the push macro is assumed. -/
theorem enumeratorHalts_of_inconsistent (noncollision : E.first ≠ cI E.second 0)
    (refutation : Inconsistent E) : EnumeratorHalts E := by
  obtain ⟨proofWord, _, proofRuns⟩ := compiles_of_derives noncollision refutation
  let mainWord : List CCmd := proofWord ++ pushWord ++ [.shift, .shift]
  let resetWord : List CCmd :=
    [.shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .mp 0] ++ mainWord
  let N : Nat := cWrapCmd (.ax 0 1 0) (cEncodeWordAt 0 resetWord)
  have hN : 2 ≤ N := left_le_cPair 2 _
  obtain stopped | ⟨beforeShift, reaches⟩ := reaches_or_halts (E := E) (N + 1) (by omega)
  · exact stopped
  · apply reaches
    cases hs : stepCmd E .shift beforeShift with
    | none =>
      apply Terminates.stop
      simp [enumStep, stepPl, cDecodeStep, cFst_cPair, cSnd_cPair, hs]
    | some m =>
      have firstStep : enumStep E ⟨N + 1, 0, beforeShift⟩ = some ⟨N + 2, N + 1, m⟩ := by
        simp [enumStep, stepPl, cDecodeStep, cFst_cPair, cSnd_cPair, hs]
      refine Terminates.advance firstStep ?_
      let afterAX : CMem :=
        ⟨if 0 ≠ m.d + 1 ∧ 0 ≠ m.h + 0 then cAxG 0 (m.d + 1) (m.h + 0) else 0,
          cPair (cAxA16 0 (m.d + 1) (m.h + 0))
            (cPair (cAxA5' 0 (m.d + 1) (m.h + 0))
              (cPair (cAxA2 (m.d + 1) (m.h + 0))
                (cPair (cAxA7 0 (m.d + 1) (m.h + 0) m.d)
                  (cPair (cQ m.d m.h)
                    (cPair E.fourth (cPair E.third (cPair E.second
                      (cPair E.first (cPair m.t m.w))))))))), 0, 0⟩
      have axStep : enumStep E ⟨N + 2, N + 1, m⟩ =
          some ⟨N + 2, cEncodeWordAt 0 resetWord, afterAX⟩ := by
        have hne : (0 : Nat) ≠ m.d + 1 := by omega
        unfold enumStep stepPl
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, N, decode_wrap,
          stepCmd, prepend, cStepCmd, hne]
        rfl
      refine Terminates.advance axStep ?_
      refine terminates_of_word_none resetWord (N + 2) afterAX ?_
      obtain ⟨out, hypothesis, _, proofRun⟩ := proofRuns (cPair m.t m.w)
      have haltEnd : runCmds E [.shift, .shift] ⟨0, cPair 1 out, 0, 0⟩ = none := by
        simp [runCmds, stepCmd, cStepCmd]
      have mainStops : runCmds E mainWord ⟨0, cPair m.t m.w, 0, 0⟩ = none := by
        have proofAndPush : TailOk E (proofWord ++ pushWord) ⟨0, cPair m.t m.w, 0, 0⟩
            ⟨0, cPair 1 out, 0, 0⟩ :=
          tailOk_trans proofRun (pushWord_ok noncollision 1 out 0 hypothesis)
        exact tailOk_none_of_append proofAndPush haltEnd
      have resetRuns : TailOk E
          [.shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .mp 0]
          afterAX ⟨0, cPair m.t m.w, 0, 0⟩ := by
        refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
          (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
            (tailOk_shift_step ?_))))))))
        exact tailOk_cons_some (by simp [stepCmd, cStepCmd, noncollision]) (tailOk_nil _)
      exact tailOk_none_of_append resetRuns mainStops

/-- Full abstract adequacy for the before-AX enumerator and its four-axiom extension. -/
theorem enumeratorHalts_iff_inconsistent (noncollision : E.first ≠ cI E.second 0) :
    EnumeratorHalts E ↔ Inconsistent E :=
  ⟨inconsistent_of_enumeratorHalts, enumeratorHalts_of_inconsistent noncollision⟩

theorem enumerator_nonhalting_iff_consistent (noncollision : E.first ≠ cI E.second 0) :
    (¬ EnumeratorHalts E) ↔ Consistent E :=
  not_congr (enumeratorHalts_iff_inconsistent noncollision)

end Turing.Calculus.CGB2.BeforeAX
