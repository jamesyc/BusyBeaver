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
Reset capabilities supply an actual word and its uniform execution law.
The pop word depends only on the finite prefix length.
-/

namespace Turing.Calculus.CGB2.BeforeAX
open Turing.Calculus.CGB2

def runCmds (E : ExtraAxioms Nat) : List CCmd → CMem → Option CMem
  | [], m => some m
  | cmd :: rest, m =>
    match stepCmd E cmd m with
    | none => none
    | some out => runCmds E rest out

theorem runCmds_append (E : ExtraAxioms Nat) (a b : List CCmd) (m : CMem) :
    runCmds E (a ++ b) m = (runCmds E a m).bind (runCmds E b) := by
  induction a generalizing m with
  | nil => rfl
  | cons cmd a ih =>
    simp only [List.cons_append, runCmds]
    cases stepCmd E cmd m with
    | none => rfl
    | some out => exact ih out

def TailOk (E : ExtraAxioms Nat) (cs : List CCmd) (a b : CMem) : Prop :=
  runCmds E cs a = none ∨ runCmds E cs a = some b

variable {E : ExtraAxioms Nat}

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

/-- An executable reset capability: save the old top and clear all working
registers, uniformly over the existing stack. A concrete prefix must prove this
law for its chosen word. -/
structure Reset (E : ExtraAxioms Nat) where
  word : List CCmd
  runs (t W d h : Nat) : TailOk E word ⟨t, W, d, h⟩ ⟨0, cPair t W, 0, 0⟩

def shiftMemory (m : CMem) : CMem := ⟨m.h, cSnd m.w, m.d, cFst m.w⟩

def shiftMemoryRep : Nat → CMem → CMem
  | 0, m => m
  | n + 1, m => shiftMemoryRep n (shiftMemory m)

theorem tailOk_shifts (n : Nat) (m : CMem) :
    TailOk E (List.replicate n .shift) m (shiftMemoryRep n m) := by
  induction n generalizing m with
  | zero => exact tailOk_nil _
  | succ n ih =>
    have next := tailOk_shift_step (t := m.t) (x := cFst m.w) (w := cSnd m.w)
      (d := m.d) (h := m.h) (ih (shiftMemory m))
    simpa only [cPair_cFst_cSnd, List.replicate_succ, shiftMemoryRep] using next

theorem shiftMemoryRep_prefix (xs : List Nat) (t h x y w d : Nat) :
    shiftMemoryRep (xs.length + 2)
      ⟨t, (xs ++ [x, y]).foldr cPair w, d, h⟩ = ⟨x, w, d, y⟩ := by
  induction xs generalizing t h with
  | nil => simp [shiftMemoryRep, shiftMemory]
  | cons p ps ih =>
    simpa only [List.length_cons, Nat.add_right_comm, List.cons_append,
      List.foldr_cons, shiftMemoryRep, shiftMemory, cFst_cPair, cSnd_cPair] using ih h p

/-- AX always pushes the same five base entries, followed by the selected
finite prefix and the old top. -/
def axOutput (E : ExtraAxioms Nat) (a x y : Nat) (m : CMem) : CMem :=
  ⟨if a ≠ m.d + x ∧ a ≠ m.h + y then cAxG a (m.d + x) (m.h + y) else 0,
    ([cAxA16 a (m.d + x) (m.h + y), cAxA5' a (m.d + x) (m.h + y),
      cAxA2 (m.d + x) (m.h + y), cAxA7 a (m.d + x) (m.h + y) m.d,
      cQ m.d m.h] ++ E.entries ++ [m.t]).foldr cPair m.w, 0, 0⟩

theorem stepCmd_ax (a x y : Nat) (m : CMem) :
    stepCmd E (.ax a x y) m = some (axOutput E a x y m) := by
  simp only [stepCmd, cStepCmd, axOutput, List.foldr_append, List.foldr_cons,
    List.foldr_nil, prepend_pair]
  rfl

/-- Any finite prefix ending in two entries with a failed MP0 comparison
admits the same length-indexed save-and-clear construction. -/
def Reset.ofSuffix (initial : List Nat) (antecedent hypothesis : Nat)
    (entries : E.entries = initial ++ [antecedent, hypothesis])
    (noncollision : hypothesis ≠ cI antecedent 0) : Reset E where
  word := .ax 0 0 0 :: (List.replicate (E.entries.length + 5) .shift ++ [.mp 0])
  runs t W d h := by
    apply tailOk_cons_some (stepCmd_ax 0 0 0 _)
    let xs := [cAxA16 0 (d + 0) (h + 0), cAxA5' 0 (d + 0) (h + 0),
      cAxA2 (d + 0) (h + 0), cAxA7 0 (d + 0) (h + 0) d, cQ d h] ++ initial
    have shifted := tailOk_shifts (E := E) (xs.length + 2)
      ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
        (xs ++ [antecedent, hypothesis]).foldr cPair (cPair t W), 0, 0⟩
    rw [shiftMemoryRep_prefix] at shifted
    have cleared : TailOk E [.mp 0] ⟨antecedent, cPair t W, 0, hypothesis⟩
        ⟨0, cPair t W, 0, 0⟩ :=
      tailOk_cons_some (by simp [stepCmd, cStepCmd, noncollision]) (tailOk_nil _)
    simpa [xs, axOutput, entries, List.foldr_append, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using tailOk_trans shifted cleared

/-- Remove one stack cell while preserving the old top. The shift count is
computed from the finite prefix, including the empty prefix. -/
def popWord (E : ExtraAxioms Nat) : List CCmd :=
  [.ax 0 0 0] ++ List.replicate (E.entries.length + 7) .shift

theorem popWord_ok (t x W d h : Nat) :
    TailOk E (popWord E) ⟨t, cPair x W, d, h⟩ ⟨t, W, 0, x⟩ := by
  apply tailOk_cons_some (stepCmd_ax 0 0 0 _)
  let xs := [cAxA16 0 (d + 0) (h + 0), cAxA5' 0 (d + 0) (h + 0),
    cAxA2 (d + 0) (h + 0), cAxA7 0 (d + 0) (h + 0) d, cQ d h] ++ E.entries
  have shifted := tailOk_shifts (E := E) (xs.length + 2)
    ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
      (xs ++ [t, x]).foldr cPair W, 0, 0⟩
  rw [shiftMemoryRep_prefix] at shifted
  simpa [xs, axOutput, List.foldr_append, List.foldr_cons, List.foldr_nil,
    List.nil_append,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using shifted

/-- A positive implication consequent rules out collision with MP0. -/
theorem implication_positive_noncollision {a b x : Nat} (positive : 0 < b) :
    cI a b ≠ cI x 0 := by
  intro equal
  have pairs : cPair b a = cPair 0 x := by unfold cI at equal; omega
  have heads := congrArg cFst pairs
  simp only [cFst_cPair] at heads
  omega

end Turing.Calculus.CGB2.BeforeAX
