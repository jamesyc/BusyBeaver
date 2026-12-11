/-
Proof-word methods adapted from Turing.Calculus.CGB2.Enumerator.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see retained notice.
-/
module
public import Turing.Calculus.CGB2.BeforeAX.Core
@[expose] public section

/-! # Uniform stack macros for the before-AX arrangement

`TailOk` deliberately admits an earlier legitimate halt. No nonhalting
assumption and no bound on a register value is hidden in these contracts.
The sole extra premise in the push macro is the displayed noncollision of
the first added axiom with an implication whose consequent is zero.
-/

namespace Turing.Calculus.CGB2.BeforeAX
open Turing.Calculus.CGB2

def runCmds (E : ExtraAxioms) : List CCmd → CMem → Option CMem
  | [], m => some m
  | cmd :: rest, m =>
    match stepCmd E cmd m with
    | none => none
    | some out => runCmds E rest out

theorem runCmds_append (E : ExtraAxioms) (a b : List CCmd) (m : CMem) :
    runCmds E (a ++ b) m = (runCmds E a m).bind (runCmds E b) := by
  induction a generalizing m with
  | nil => rfl
  | cons cmd a ih =>
    simp only [List.cons_append, runCmds]
    cases stepCmd E cmd m with
    | none => rfl
    | some out => exact ih out

def TailOk (E : ExtraAxioms) (cs : List CCmd) (a b : CMem) : Prop :=
  runCmds E cs a = none ∨ runCmds E cs a = some b

variable {E : ExtraAxioms}

theorem tailOk_nil (m : CMem) : TailOk E [] m m := Or.inr rfl

theorem tailOk_trans {a b : List CCmd} {x y z : CMem}
    (ha : TailOk E a x y) (hb : TailOk E b y z) : TailOk E (a ++ b) x z := by
  rw [TailOk, runCmds_append]
  rcases ha with ha | ha
  · rw [ha]; exact Or.inl rfl
  · rw [ha]; exact hb

theorem tailOk_cons_some {cmd : CCmd} {cs : List CCmd} {x y z : CMem}
    (hs : stepCmd E cmd x = some y) (ht : TailOk E cs y z) : TailOk E (cmd :: cs) x z := by
  simpa [TailOk, runCmds, hs] using ht

theorem tailOk_shift_step {cs : List CCmd} {t x w d h : Nat} {out : CMem}
    (ht : TailOk E cs ⟨h, w, d, x⟩ out) :
    TailOk E (.shift :: cs) ⟨t, cPair x w, d, h⟩ out := by
  by_cases h1 : t + h = 1
  · left; simp [runCmds, stepCmd, cStepCmd, h1]
  · exact tailOk_cons_some (by simp [stepCmd, cStepCmd, h1]) ht

/-- AX followed by exactly nine SHIFTs and MP0. -/
def pushWord : List CCmd :=
  [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .mp 0]

/-- The uniform push contract, valid for arbitrary depth, hypothesis and stack. -/
theorem pushWord_ok (noncollision : E.first ≠ cI E.second 0) (t W d h : Nat) :
    TailOk E pushWord ⟨t, W, d, h⟩ ⟨0, cPair t W, 0, 0⟩ := by
  unfold pushWord
  refine tailOk_cons_some
    (y := ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
      cPair (cAxA16 0 (d + 0) (h + 0))
        (cPair (cAxA5' 0 (d + 0) (h + 0))
          (cPair (cAxA2 (d + 0) (h + 0))
            (cPair (cAxA7 0 (d + 0) (h + 0) d)
              (cPair (cQ d h)
                (cPair E.fourth (cPair E.third (cPair E.second (cPair E.first (cPair t W))))))))),
      0, 0⟩) rfl ?_
  refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
    (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
      (tailOk_shift_step ?_))))))))
  exact tailOk_cons_some (by simp [stepCmd, cStepCmd, noncollision]) (tailOk_nil _)

def popWord : List CCmd := pushWord ++ [.shift, .shift]

/-- Pop one stack entry into the hypothesis while preserving the old top. -/
theorem popWord_ok (noncollision : E.first ≠ cI E.second 0) (t x W d h : Nat) :
    TailOk E popWord ⟨t, cPair x W, d, h⟩ ⟨t, W, 0, x⟩ := by
  unfold popWord
  exact tailOk_trans (pushWord_ok noncollision t (cPair x W) d h)
    (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))

def cleanupWord : List CCmd := popWord ++ popWord ++ popWord ++ popWord

/-- Remove precisely the four surplus entries after the original six-SHIFT
GEN extraction. This is the new GEN correction needed by the bundle's
proof-word argument; it preserves the generalized formula for every label. -/
theorem generalization_cleanup (noncollision : E.first ≠ cI E.second 0)
    (label formula W : Nat) :
    TailOk E cleanupWord
      ⟨cQ label formula, cPair E.third (cPair E.second (cPair E.first (cPair 0 W))), 0, E.fourth⟩
      ⟨cQ label formula, W, 0, 0⟩ := by
  unfold cleanupWord
  exact tailOk_trans (tailOk_trans (tailOk_trans
    (popWord_ok noncollision (cQ label formula) E.third
      (cPair E.second (cPair E.first (cPair 0 W))) 0 E.fourth)
    (popWord_ok noncollision (cQ label formula) E.second (cPair E.first (cPair 0 W)) 0 E.third))
    (popWord_ok noncollision (cQ label formula) E.first (cPair 0 W) 0 E.second))
    (popWord_ok noncollision (cQ label formula) 0 W 0 E.first)

/-- The premise of `pushWord_ok` follows from the first axiom's positive
implication consequent; no evaluation of its large Cantor code is required. -/
theorem implication_positive_noncollision {a b x : Nat} (positive : 0 < b) :
    cI a b ≠ cI x 0 := by
  intro equal
  have pairs : cPair b a = cPair 0 x := by unfold cI at equal; omega
  have heads := congrArg cFst pairs
  simp only [cFst_cPair] at heads
  omega

end Turing.Calculus.CGB2.BeforeAX
