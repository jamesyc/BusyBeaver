/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Turing.Calculus.CGB2.Codes
public import Turing.Machine.Simulation

/-! A constructive three-command enumerator for C_NEQ + G_B2, with
soundness, proof compilation, and completeness of the candidate schedule. -/

@[expose] public section

namespace Turing.Calculus.CGB2

open Turing.Machine.Simulation (Terminates)

/-! ## Command execution -/

structure CMem : Type where
  t : Nat
  w : Nat
  d : Nat
  h : Nat
  deriving DecidableEq, Repr

structure CStore : Type where
  np : Nat
  pl : Nat
  mem : CMem
  deriving DecidableEq, Repr

inductive CCmd : Type
  | shift
  | mp (x : Nat)
  | ax (a x y : Nat)
  deriving DecidableEq, Repr

/-- Decode a command and its unconsumed tail. The two AX increments appear
in reverse operand order in the nested pair. -/
def cDecodeStep (code : Nat) : CCmd × Nat :=
  let tag := cFst code
  let rest := cSnd code
  if tag = 0 then (.shift, rest)
  else if tag = 1 then (.mp (cFst rest), cSnd rest)
  else (.ax (tag - 2) (cFst (cSnd rest)) (cFst rest), cSnd (cSnd rest))

/-- Execute a command on formula, stack, depth, and hypothesis registers. -/
def cStepCmd (cmd : CCmd) (m : CMem) : Option CMem :=
  match cmd with
  | .shift =>
    if m.t + m.h = 1 then none
    else some ⟨m.h, cSnd m.w, m.d, cFst m.w⟩
  | .mp x =>
    let d' := m.d + x
    if m.h = cI m.t d' then
      some ⟨d', cPair 0 m.w, d', 0⟩
    else
      some ⟨0, m.w, d', 0⟩
  | .ax a x y =>
    let u := m.d
    let d2 := u + x
    let h2 := m.h + y
    let w0 := cPair m.t m.w
    let w1 := cPair (cQ u m.h) w0
    let w2 := cPair (cAxA7 a d2 h2 u) w1
    let w3 := cPair (cAxA2 d2 h2) w2
    let w4 := cPair (cAxA5' a d2 h2) w3
    let w5 := cPair (cAxA16 a d2 h2) w4
    let t' := if a ≠ d2 ∧ a ≠ h2 then cAxG a d2 h2 else 0
    some ⟨t', w5, 0, 0⟩

/-- Update the command stream, including the extra depth field consumed
when AX meets the updated depth. -/
def cStepPl (code : Nat) (m : CMem) : Option (Nat × CMem) :=
  let dec := cDecodeStep code
  match dec.1 with
  | .ax a x y =>
    match cStepCmd (.ax a x y) m with
    | none => none
    | some mem' =>
      if a = m.d + x then some (cSnd dec.2, ⟨0, mem'.w, cFst dec.2, 0⟩)
      else some (dec.2, mem')
  | cmd =>
    match cStepCmd cmd m with
    | none => none
    | some mem' => some (dec.2, mem')

/-- When a candidate starts, decode a forced SHIFT with encoded tail equal to its index. -/
def cEnumStep (st : CStore) : Option CStore :=
  let np' := if st.pl = 0 then st.np + 1 else st.np
  let code := if st.pl = 0 then cPair 0 st.np else st.pl - 1
  match cStepPl code st.mem with
  | none => none
  | some (pl', mem') => some ⟨np', pl', mem'⟩

def cInitStore : CStore := ⟨2, 0, ⟨0, 0, 0, 0⟩⟩

/-- Constructive halting predicate for the 3-command proof enumerator. -/
def CEnumHalts : Prop := Terminates cEnumStep cInitStore

/-! ## Soundness -/

private inductive cStackValid : Nat → Prop
  | zero : cStackValid 0
  | pair {x w : Nat} : CGB2Proof x → cStackValid w → cStackValid (cPair x w)

private theorem cStackValid_unpair {w : Nat} (hw : cStackValid w) :
    CGB2Proof (cFst w) ∧ cStackValid (cSnd w) := by
  cases hw with
  | zero =>
    have h0 : cPair 0 0 = 0 := rfl
    rw [← h0, cFst_cPair, cSnd_cPair]
    exact ⟨CGB2Proof.ax0, cStackValid.zero⟩
  | @pair x w' hx hw' =>
    rw [cFst_cPair, cSnd_cPair]
    exact ⟨hx, hw'⟩

private def cMemValid (m : CMem) : Prop :=
  CGB2Proof m.t ∧ CGB2Proof m.h ∧ cStackValid m.w

private theorem cStepCmd_preserves {cmd : CCmd} {m m' : CMem}
    (hm : cMemValid m) (hstep : cStepCmd cmd m = some m') : cMemValid m' := by
  rcases hm with ⟨ht, hh, hw⟩
  cases cmd with
  | shift =>
    simp only [cStepCmd] at hstep
    by_cases h1 : m.t + m.h = 1
    · rw [ite_eq_left h1] at hstep; cases hstep
    · rw [ite_eq_right h1] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      rcases cStackValid_unpair hw with ⟨hf, hs⟩
      exact ⟨hh, hf, hs⟩
  | mp x =>
    simp only [cStepCmd] at hstep
    by_cases heq : m.h = cI m.t (m.d + x)
    · rw [ite_eq_left heq] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨CGB2Proof.mp (heq ▸ hh) ht, CGB2Proof.ax0, cStackValid.pair CGB2Proof.ax0 hw⟩
    · rw [ite_eq_right heq] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      exact ⟨CGB2Proof.ax0, CGB2Proof.ax0, hw⟩
  | ax a x y =>
    simp only [cStepCmd, Option.some.injEq] at hstep
    subst hstep
    dsimp only [cMemValid]
    have hw0 := cStackValid.pair ht hw
    have hw1 := cStackValid.pair (CGB2Proof.gen m.d hh) hw0
    have hw2 :=
      cStackValid.pair (CGB2Proof.axA7 a (m.d + x) (m.h + y) m.d (Nat.le_add_right m.d x)) hw1
    have hw3 := cStackValid.pair (CGB2Proof.axA2 (m.d + x) (m.h + y)) hw2
    have hw4 := cStackValid.pair (CGB2Proof.axA5' a (m.d + x) (m.h + y)) hw3
    have hw5 := cStackValid.pair (CGB2Proof.axA16 a (m.d + x) (m.h + y)) hw4
    refine ⟨?_, CGB2Proof.ax0, hw5⟩
    by_cases hne : a ≠ m.d + x ∧ a ≠ m.h + y
    · rw [ite_eq_left hne]; exact CGB2Proof.axG a (m.d + x) (m.h + y) hne.1 hne.2
    · rw [ite_eq_right hne]; exact CGB2Proof.ax0

private theorem cStepCmd_halt_inconsistent {cmd : CCmd} {m : CMem}
    (hm : cMemValid m) (hstep : cStepCmd cmd m = none) : CGB2Inconsistent := by
  rcases hm with ⟨ht, hh, _⟩
  cases cmd with
  | shift =>
    simp only [cStepCmd] at hstep
    by_cases heq : m.t + m.h = 1
    · have h1 : m.t = 1 ∨ m.h = 1 := by omega
      rcases h1 with h | h
      · change CGB2Proof 1; rwa [← h]
      · change CGB2Proof 1; rwa [← h]
    · rw [ite_eq_right heq] at hstep; cases hstep
  | mp x =>
    simp only [cStepCmd] at hstep
    by_cases heq : m.h = cI m.t (m.d + x)
    · rw [ite_eq_left heq] at hstep; cases hstep
    · rw [ite_eq_right heq] at hstep; cases hstep
  | ax a x y =>
    simp only [cStepCmd] at hstep
    cases hstep

private theorem cStepPl_preserves {code pl' : Nat} {m m' : CMem}
    (hm : cMemValid m) (hstep : cStepPl code m = some (pl', m')) : cMemValid m' := by
  unfold cStepPl at hstep
  dsimp only at hstep
  cases hd : (cDecodeStep code).1 with
  | shift =>
    rw [hd] at hstep; dsimp only at hstep
    cases hc : cStepCmd .shift m with
    | none => rw [hc] at hstep; cases hstep
    | some mem' =>
      rw [hc] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl⟩; exact cStepCmd_preserves hm hc
  | mp x =>
    rw [hd] at hstep; dsimp only at hstep
    cases hc : cStepCmd (.mp x) m with
    | none => rw [hc] at hstep; cases hstep
    | some mem' =>
      rw [hc] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl⟩; exact cStepCmd_preserves hm hc
  | ax a x y =>
    rw [hd] at hstep; dsimp only at hstep
    cases hc : cStepCmd (.ax a x y) m with
    | none => rw [hc] at hstep; cases hstep
    | some mem' =>
      rw [hc] at hstep; dsimp only at hstep
      have hv := cStepCmd_preserves hm hc
      by_cases had : a = m.d + x
      · rw [ite_eq_left had] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        exact ⟨CGB2Proof.ax0, CGB2Proof.ax0, hv.2.2⟩
      · rw [ite_eq_right had] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩; exact hv

private theorem cStepPl_halt_inconsistent {code : Nat} {m : CMem}
    (hm : cMemValid m) (hnone : cStepPl code m = none) : CGB2Inconsistent := by
  unfold cStepPl at hnone
  dsimp only at hnone
  cases hd : (cDecodeStep code).1 with
  | shift =>
    rw [hd] at hnone; dsimp only at hnone
    cases hc : cStepCmd .shift m with
    | none => exact cStepCmd_halt_inconsistent hm hc
    | some _ => rw [hc] at hnone; cases hnone
  | mp x =>
    rw [hd] at hnone; dsimp only at hnone
    cases hc : cStepCmd (.mp x) m with
    | none => exact cStepCmd_halt_inconsistent hm hc
    | some _ => rw [hc] at hnone; cases hnone
  | ax a x y =>
    rw [hd] at hnone; dsimp only at hnone
    cases hc : cStepCmd (.ax a x y) m with
    | none => exact cStepCmd_halt_inconsistent hm hc
    | some _ =>
      rw [hc] at hnone; dsimp only at hnone; by_cases had : a = m.d + x <;> simp [had] at hnone

theorem cGB2Inconsistent_of_cEnumHalts (h : CEnumHalts) : CGB2Inconsistent := by
  have haux : ∀ st : CStore, Terminates cEnumStep st →
      cMemValid st.mem → CGB2Inconsistent := by
    intro st hterm
    induction hterm with
    | @stop s hnone =>
      intro hvalid
      unfold cEnumStep at hnone
      dsimp only at hnone
      cases hc : cStepPl (if s.pl = 0 then cPair 0 s.np else s.pl - 1) s.mem with
      | none => exact cStepPl_halt_inconsistent hvalid hc
      | some res => rcases res with ⟨pl', mem'⟩; rw [hc] at hnone; cases hnone
    | @advance s s' hstep _ ih =>
      intro hvalid
      unfold cEnumStep at hstep
      dsimp only at hstep
      cases hc : cStepPl (if s.pl = 0 then cPair 0 s.np else s.pl - 1) s.mem with
      | none => rw [hc] at hstep; cases hstep
      | some res =>
        rcases res with ⟨pl', mem'⟩
        rw [hc] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        exact ih (cStepPl_preserves hvalid hc)
  exact haux cInitStore h ⟨CGB2Proof.ax0, CGB2Proof.ax0, cStackValid.zero⟩

/-! ## Proof compilation and completeness -/

def cWrapCmd : CCmd → Nat → Nat
  | .shift, tail => cPair 0 tail
  | .mp x, tail => cPair 1 (cPair x tail)
  | .ax a x y, tail => cPair (a + 2) (cPair y (cPair x tail))

def cConsCmd (cmd : CCmd) (tail : Nat) : Nat := cWrapCmd cmd tail + 1

def cEncodeWord : List CCmd → Nat
  | [] => 0
  | c :: cs => cConsCmd c (cEncodeWord cs)

def cEncodeWordAt (d : Nat) : List CCmd → Nat
  | [] => 0
  | .shift :: cs => cConsCmd .shift (cEncodeWordAt d cs)
  | .mp x :: cs => cConsCmd (.mp x) (cEncodeWordAt (d + x) cs)
  | .ax a x y :: cs =>
    cConsCmd (.ax a x y) (if a = d + x then cPair 0 (cEncodeWordAt 0 cs) else cEncodeWordAt 0 cs)

private theorem cDecodeStep_wrapCmd (cmd : CCmd) (tail : Nat) :
    cDecodeStep (cWrapCmd cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift =>
    simp [cDecodeStep, cWrapCmd]
  | mp x =>
    simp [cDecodeStep, cWrapCmd]
  | ax a x y =>
    have h1 : a + 2 ≠ 1 := by omega
    have h2 : a + 2 - 2 = a := by omega
    simp [cDecodeStep, cWrapCmd, h1, h2]

def cRunCmds : List CCmd → CMem → Option CMem
  | [], m => some m
  | c :: cs, m =>
    match cStepCmd c m with
    | none => none
    | some m' => cRunCmds cs m'

private theorem cRunCmds_append (cs₁ cs₂ : List CCmd) (m : CMem) :
    cRunCmds (cs₁ ++ cs₂) m =
      match cRunCmds cs₁ m with
      | none => none
      | some m' => cRunCmds cs₂ m' := by
  induction cs₁ generalizing m with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, cRunCmds]
    cases cStepCmd c m with
    | none => rfl
    | some m' => exact ih m'

private def TailOk (cs : List CCmd) (m₀ m₁ : CMem) : Prop :=
  cRunCmds cs m₀ = none ∨ cRunCmds cs m₀ = some m₁

private theorem tailOk_nil (m : CMem) : TailOk [] m m := Or.inr rfl

private theorem tailOk_trans {cs₁ cs₂ : List CCmd} {m₀ m₁ m₂ : CMem}
    (h1 : TailOk cs₁ m₀ m₁) (h2 : TailOk cs₂ m₁ m₂) :
    TailOk (cs₁ ++ cs₂) m₀ m₂ := by
  rw [TailOk, cRunCmds_append]
  rcases h1 with h1 | h1
  · rw [h1]; exact Or.inl rfl
  · rw [h1]; exact h2

private theorem tailOk_cons_some {c : CCmd} {cs : List CCmd} {m₀ m₁ m₂ : CMem}
    (hs : cStepCmd c m₀ = some m₁) (ht : TailOk cs m₁ m₂) :
    TailOk (c :: cs) m₀ m₂ := by
  simpa [TailOk, cRunCmds, hs] using ht

private theorem tailOk_shift_step {cs : List CCmd} {t x w d h : Nat} {m₂ : CMem}
    (ht : TailOk cs ⟨h, w, d, x⟩ m₂) :
    TailOk (.shift :: cs) ⟨t, cPair x w, d, h⟩ m₂ := by
  by_cases h1 : t + h = 1
  · left; simp [cRunCmds, cStepCmd, h1]
  · refine tailOk_cons_some ?_ ht
    simp [cStepCmd, h1]

private theorem tailOk_none_of_append {cs₁ cs₂ : List CCmd} {m₀ m₁ : CMem}
    (h1 : TailOk cs₁ m₀ m₁) (h2 : cRunCmds cs₂ m₁ = none) :
    cRunCmds (cs₁ ++ cs₂) m₀ = none := by
  rw [cRunCmds_append]
  rcases h1 with h1 | h1
  · rw [h1]
  · rw [h1]; exact h2

private theorem cQ_ne_cI (d h a b : Nat) : cQ d h ≠ cI a b := by
  unfold cQ cI; omega

-- Proof-word compilation scheme (`cWordPA`, `cWordLA`, `cWordLRep`, and `J_i`-style
-- stack manipulation below) adapts the mathematical proof-word compilation method from
-- James Chang's proof-word construction (Appendix A.4) to the five-axiom C_NEQ + G_B2 calculus.
private def cWordPA : List CCmd :=
  [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .mp 0]

private theorem cWordPA_ok (t W d h : Nat) :
    TailOk cWordPA ⟨t, W, d, h⟩ ⟨0, cPair t W, 0, 0⟩ := by
  unfold cWordPA
  refine tailOk_cons_some (m₁ := ⟨if 0 ≠ d + 0 ∧ 0 ≠ h + 0 then cAxG 0 (d + 0) (h + 0) else 0,
      cPair (cAxA16 0 (d + 0) (h + 0))
        (cPair (cAxA5' 0 (d + 0) (h + 0))
          (cPair (cAxA2 (d + 0) (h + 0))
            (cPair (cAxA7 0 (d + 0) (h + 0) d)
              (cPair (cQ d h) (cPair t W))))), 0, 0⟩) rfl ?_
  refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
    (tailOk_shift_step ?_))))
  refine tailOk_cons_some (m₁ := ⟨0, cPair t W, 0, 0⟩) ?_ (tailOk_nil _)
  simp [cStepCmd, cQ_ne_cI]

private def cWordLA : List CCmd := cWordPA ++ [.shift, .shift]

private theorem cWordLA_ok (t x W d h : Nat) :
    TailOk cWordLA ⟨t, cPair x W, d, h⟩ ⟨t, W, 0, x⟩ := by
  unfold cWordLA
  refine tailOk_trans (cWordPA_ok t (cPair x W) d h) ?_
  refine tailOk_shift_step (tailOk_shift_step (tailOk_nil _))

private def IsStackExt : Nat → Nat → Nat → Prop
  | 0, W', W => W' = W
  | k + 1, W', W => ∃ x W₁, W' = cPair x W₁ ∧ IsStackExt k W₁ W

private theorem isStackExt_zero (W : Nat) : IsStackExt 0 W W := rfl

private theorem isStackExt_cons {k W' W : Nat} (x : Nat) (h : IsStackExt k W' W) :
    IsStackExt (k + 1) (cPair x W') W := ⟨x, W', rfl, h⟩

private def cWordLRep : Nat → List CCmd
  | 0 => []
  | k + 1 => cWordLA ++ cWordLRep k

private theorem cWordLRep_ok (k : Nat) :
    ∀ W' W t d h : Nat, IsStackExt k W' W →
      ∃ d' h' : Nat, TailOk (cWordLRep k) ⟨t, W', d, h⟩ ⟨t, W, d', h'⟩ := by
  induction k with
  | zero =>
    intro W' W t d h heq
    subst heq
    exact ⟨d, h, tailOk_nil _⟩
  | succ k ih =>
    intro W' W t d h ⟨x, W₁, hW', hext⟩
    subst hW'
    rcases ih W₁ W t 0 x hext with ⟨d', h', hrun⟩
    exact ⟨d', h', tailOk_trans (cWordLA_ok t x W₁ d h) hrun⟩

private theorem cWordPop_ok (k W' x W t d h : Nat) (hext : IsStackExt k W' (cPair x W)) :
    TailOk (cWordLRep k ++ cWordLA) ⟨t, W', d, h⟩ ⟨t, W, 0, x⟩ := by
  rcases cWordLRep_ok k W' (cPair x W) t d h hext with ⟨d', h', h1⟩
  exact tailOk_trans h1 (cWordLA_ok t x W d' h')

private theorem cWordAx_ok (a d₀ h₀ u₀ : Nat) (hu : u₀ ≤ d₀) :
    ∃ cs : List CCmd, ∀ W : Nat,
      let w0 := cPair 0 W
      let w1 := cPair (cQ u₀ 0) w0
      let w2 := cPair (cAxA7 a d₀ h₀ u₀) w1
      let w3 := cPair (cAxA2 d₀ h₀) w2
      let w4 := cPair (cAxA5' a d₀ h₀) w3
      let w5 := cPair (cAxA16 a d₀ h₀) w4
      let t' := if a ≠ d₀ ∧ a ≠ h₀ then cAxG a d₀ h₀ else 0
      TailOk cs ⟨0, W, 0, 0⟩ ⟨t', w5, 0, 0⟩ := by
  by_cases hu0 : u₀ = 0
  · subst hu0
    refine ⟨[.ax a d₀ h₀], fun W => ?_⟩
    exact tailOk_cons_some (by simp [cStepCmd]) (tailOk_nil _)
  · have hne : (0 : Nat) ≠ cI 0 u₀ := by
      unfold cI; have := left_le_cPair u₀ 0; omega
    have hadd : u₀ + (d₀ - u₀) = d₀ := by omega
    refine ⟨[.mp u₀, .ax a (d₀ - u₀) h₀], fun W => ?_⟩
    refine tailOk_cons_some (m₁ := ⟨0, W, u₀, 0⟩) (by simp [cStepCmd, hne]) ?_
    exact tailOk_cons_some (by simp [cStepCmd, hadd]) (tailOk_nil _)

private theorem compile_cGB2Proof {φ : Nat} (h : CGB2Proof φ) :
    ∃ (cs : List CCmd) (k : Nat), ∀ W : Nat, ∃ W' h' : Nat,
      IsStackExt k W' W ∧ TailOk cs ⟨0, W, 0, 0⟩ ⟨φ, W', 0, h'⟩ := by
  induction h with
  | ax0 =>
    exact ⟨[], 0, fun W => ⟨W, 0, isStackExt_zero W, tailOk_nil _⟩⟩
  | axA2 d h =>
    rcases cWordAx_ok 0 d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift, .shift, .shift], 2, fun W => ?_⟩
    refine ⟨cPair (cQ 0 0) (cPair 0 W), cAxA7 0 d h 0,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_zero W)), ?_⟩
    exact tailOk_trans (hwax W)
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))))
  | axA5' a d h =>
    rcases cWordAx_ok a d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift, .shift], 3, fun W => ?_⟩
    refine ⟨cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (cPair 0 W)), cAxA2 d h,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _ (isStackExt_zero W))), ?_⟩
    exact tailOk_trans (hwax W)
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _))))
  | axA16 a d h =>
    rcases cWordAx_ok a d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift], 4, fun W => ?_⟩
    refine ⟨cPair (cAxA2 d h) (cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (cPair 0 W))), cAxA5' a d h,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _
        (isStackExt_zero W)))), ?_⟩
    exact tailOk_trans (hwax W) (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))
  | axA7 a d h u hu =>
    rcases cWordAx_ok a d h u hu with ⟨wax, hwax⟩
    refine ⟨wax ++ [.shift, .shift, .shift, .shift, .shift], 1, fun W => ?_⟩
    refine ⟨cPair 0 W, cQ u 0, isStackExt_cons _ (isStackExt_zero W), ?_⟩
    exact tailOk_trans (hwax W)
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
        (tailOk_shift_step (tailOk_nil _))))))
  | axG a d h had hah =>
    rcases cWordAx_ok a d h 0 (Nat.zero_le d) with ⟨wax, hwax⟩
    refine ⟨wax, 6, fun W => ?_⟩
    refine ⟨cPair (cAxA16 a d h) (cPair (cAxA5' a d h) (cPair (cAxA2 d h)
        (cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (cPair 0 W))))), 0,
      isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _ (isStackExt_cons _
        (isStackExt_cons _ (isStackExt_cons _ (isStackExt_zero W)))))), ?_⟩
    have hw := hwax W
    dsimp only at hw
    rw [ite_eq_left ⟨had, hah⟩] at hw
    exact hw
  | @mp a b _ _ ih1 ih2 =>
    rcases ih1 with ⟨w₁, k₁, hw1⟩
    rcases ih2 with ⟨w₂, k₂, hw2⟩
    refine ⟨w₁ ++ cWordPA ++ w₂ ++ (cWordLRep k₂ ++ cWordLA) ++ [.mp b] ++ cWordPA ++ [.shift,
      .shift],
      k₁, fun W => ?_⟩
    rcases hw1 W with ⟨W₁, h₁, hext1, hrun1⟩
    rcases hw2 (cPair (cI a b) W₁) with ⟨W₂, h₂, hext2, hrun2⟩
    refine ⟨W₁, 0, hext1, ?_⟩
    have hA := tailOk_trans hrun1 (cWordPA_ok (cI a b) W₁ 0 h₁)
    have hB := tailOk_trans hA hrun2
    have hC := tailOk_trans hB (cWordPop_ok k₂ W₂ (cI a b) W₁ a 0 h₂ hext2)
    have hD : TailOk [.mp b] ⟨a, W₁, 0, cI a b⟩ ⟨b, cPair 0 W₁, b, 0⟩ :=
      tailOk_cons_some (by simp [cStepCmd]) (tailOk_nil _)
    have hE := tailOk_trans hC hD
    have hF := tailOk_trans hE (cWordPA_ok b (cPair 0 W₁) b 0)
    exact tailOk_trans hF (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))
  | @gen d a _ ih =>
    rcases ih with ⟨wa, ka, hwa⟩
    let wq : List CCmd := [.shift, .ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift]
    let wpre : List CCmd := if d = 0 then wq else .mp d :: wq
    refine ⟨wa ++ cWordPA ++ wpre, ka, fun W => ?_⟩
    rcases hwa W with ⟨W₁, h₁, hext1, hrun1⟩
    refine ⟨W₁, 0, hext1, ?_⟩
    have hA := tailOk_trans hrun1 (cWordPA_ok a W₁ 0 h₁)
    have hq : TailOk wq ⟨0, cPair a W₁, d, 0⟩ ⟨cQ d a, W₁, 0, 0⟩ := by
      refine tailOk_shift_step ?_
      refine tailOk_cons_some (m₁ := ⟨if 0 ≠ d + 0 ∧ 0 ≠ a + 0 then cAxG 0 (d + 0) (a + 0) else 0,
        cPair (cAxA16 0 (d + 0) (a + 0))
          (cPair (cAxA5' 0 (d + 0) (a + 0))
            (cPair (cAxA2 (d + 0) (a + 0))
              (cPair (cAxA7 0 (d + 0) (a + 0) d)
                (cPair (cQ d a) (cPair 0 W₁))))), 0, 0⟩) rfl ?_
      exact tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
        (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _))))))
    have hpre : TailOk wpre ⟨0, cPair a W₁, 0, 0⟩ ⟨cQ d a, W₁, 0, 0⟩ := by
      by_cases hd0 : d = 0
      · subst hd0; simpa [wpre] using hq
      · have hne : (0 : Nat) ≠ cI 0 d := by
          unfold cI; have := left_le_cPair d 0; omega
        simp only [wpre, ite_eq_right hd0]
        refine tailOk_cons_some (m₁ := ⟨0, cPair a W₁, d, 0⟩) (by simp [cStepCmd, hne]) hq
    exact tailOk_trans hA hpre

private theorem terminates_of_cRunCmds_none (cs : List CCmd) (np : Nat) (m : CMem)
    (hnone : cRunCmds cs m = none) :
    Terminates cEnumStep ⟨np, cEncodeWordAt m.d cs, m⟩ := by
  induction cs generalizing m with
  | nil => simp [cRunCmds] at hnone
  | cons c cs ih =>
    cases c with
    | shift =>
      have hne0 : cEncodeWordAt m.d (.shift :: cs) ≠ 0 := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      have hsub : cEncodeWordAt m.d (.shift :: cs) - 1 = cWrapCmd .shift (cEncodeWordAt m.d cs) :=
        by
        simp only [cEncodeWordAt, cConsCmd]; omega
      simp only [cRunCmds] at hnone
      cases hs : cStepCmd .shift m with
      | none =>
        refine Terminates.stop ?_
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
      | some m' =>
        rw [hs] at hnone
        have hd_eq : m'.d = m.d := by
          dsimp only [cStepCmd] at hs; by_cases h1 : m.t + m.h = 1
          · rw [ite_eq_left h1] at hs; cases hs
          · rw [ite_eq_right h1] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
        have hrec : Terminates cEnumStep ⟨np, cEncodeWordAt m.d cs, m'⟩ := by
          rw [← hd_eq]; exact ih m' hnone
        refine Terminates.advance ?_ hrec
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
    | mp x =>
      have hne0 : cEncodeWordAt m.d (.mp x :: cs) ≠ 0 := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      have hsub : cEncodeWordAt m.d (.mp x :: cs) - 1 = cWrapCmd (.mp
        x) (cEncodeWordAt (m.d + x) cs) := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      simp only [cRunCmds] at hnone
      cases hs : cStepCmd (.mp x) m with
      | none =>
        refine Terminates.stop ?_
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
      | some m' =>
        rw [hs] at hnone
        have hd_eq : m'.d = m.d + x := by
          dsimp only [cStepCmd] at hs; by_cases h1 : m.h = cI m.t (m.d + x)
          · rw [ite_eq_left h1] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
          · rw [ite_eq_right h1] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
        have hrec : Terminates cEnumStep ⟨np, cEncodeWordAt (m.d + x) cs, m'⟩ :=
          by
          rw [← hd_eq]; exact ih m' hnone
        refine Terminates.advance ?_ hrec
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
    | ax a x y =>
      let tail := if a = m.d + x then cPair 0 (cEncodeWordAt 0 cs) else cEncodeWordAt 0 cs
      have hne0 : cEncodeWordAt m.d (.ax a x y :: cs) ≠ 0 := by
        simp only [cEncodeWordAt, cConsCmd]; omega
      have hsub : cEncodeWordAt m.d (.ax a x y :: cs) - 1 = cWrapCmd (.ax a x y) tail := by
        simp only [cEncodeWordAt, cConsCmd, tail]; omega
      simp only [cRunCmds] at hnone
      cases hs : cStepCmd (.ax a x y) m with
      | none =>
        refine Terminates.stop ?_
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
      | some m' =>
        rw [hs] at hnone
        have hm' : m'.d = 0 ∧ m'.h = 0 ∧ (a = m.d + x → m'.t = 0) := by
          dsimp only [cStepCmd] at hs; simp only [Option.some.injEq] at hs; subst hs
          refine ⟨rfl, rfl, fun had => ?_⟩
          simp [had]
        have hrec : Terminates cEnumStep ⟨np, cEncodeWordAt 0 cs, m'⟩ := by
          rw [← hm'.1]; exact ih m' hnone
        refine Terminates.advance ?_ hrec
        unfold cEnumStep cStepPl
        simp only [hne0, ↓reduceIte, hsub, cDecodeStep_wrapCmd, hs]
        by_cases had : a = m.d + x
        · simp only [had, ↓reduceIte, tail, cFst_cPair, cSnd_cPair]
          cases m' with
          | mk mt mw md mh =>
            dsimp only at hm'
            rw [hm'.2.2 had, hm'.1, hm'.2.1]
        · simp only [had, ↓reduceIte, tail]

private theorem cDecodeStep_snd_le (code : Nat) : (cDecodeStep code).2 ≤ code := by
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

private theorem cStepPl_snd_le {code pl' : Nat} {m m' : CMem}
    (h : cStepPl code m = some (pl', m')) : pl' ≤ code := by
  unfold cStepPl at h
  dsimp only at h
  cases hd : (cDecodeStep code).1 with
  | shift =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmd .shift m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact cDecodeStep_snd_le code
  | mp x =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmd (.mp x) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact cDecodeStep_snd_le code
  | ax a x y =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmd (.ax a x y) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h
      by_cases had : a = m.d + x
      · rw [ite_eq_left had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact Nat.le_trans (cSnd_le _) (cDecodeStep_snd_le code)
      · rw [ite_eq_right had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact cDecodeStep_snd_le code

private theorem cEnum_drain_pl (pl np : Nat) (m : CMem) :
    Terminates cEnumStep ⟨np, pl, m⟩ ∨
    ∃ m' : CMem, (Terminates cEnumStep ⟨np, 0, m'⟩ →
      Terminates cEnumStep ⟨np, pl, m⟩) := by
  induction pl using Nat.strongRecOn generalizing m with
  | ind pl ih =>
    cases pl with
    | zero => exact Or.inr ⟨m, id⟩
    | succ pl' =>
      cases hst : cEnumStep ⟨np, pl' + 1, m⟩ with
      | none => exact Or.inl (Terminates.stop hst)
      | some st' =>
        have hst_eq : st'.np = np ∧ st'.pl ≤ pl' := by
          unfold cEnumStep at hst
          dsimp only at hst
          have hne0 : pl' + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Nat.add_sub_cancel] at hst
          cases hc : cStepPl pl' m with
          | none => rw [hc] at hst; cases hst
          | some res =>
            rcases res with ⟨pl1, mem'⟩
            rw [hc] at hst
            simp only [Option.some.injEq] at hst
            subst hst
            exact ⟨rfl, cStepPl_snd_le hc⟩
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hst_eq
        rcases hst_eq with ⟨rfl, hle⟩
        rcases ih pl1 (by omega) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (Terminates.advance hst ht)
        · exact Or.inr ⟨m', fun h => Terminates.advance hst (hrec h)⟩

private theorem cEnum_reaches_or_halts (target : Nat) (htgt : 2 ≤ target) :
    CEnumHalts ∨
    ∃ m₀ : CMem, (Terminates cEnumStep ⟨target, 0, m₀⟩ → CEnumHalts) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htgt
  induction d with
  | zero => exact Or.inr ⟨⟨0, 0, 0, 0⟩, id⟩
  | succ d ih =>
    rcases ih (by omega) with hhalt | ⟨m₀, hto⟩
    · exact Or.inl hhalt
    · cases hst : cEnumStep ⟨2 + d, 0, m₀⟩ with
      | none => exact Or.inl (hto (Terminates.stop hst))
      | some st' =>
        have hnp : st'.np = 2 + (d + 1) := by
          unfold cEnumStep at hst
          dsimp only at hst
          simp only [↓reduceIte] at hst
          cases hc : cStepPl (cPair 0 (2 + d)) m₀ with
          | none => rw [hc] at hst; cases hst
          | some res =>
            rcases res with ⟨pl1, mem'⟩
            rw [hc] at hst
            simp only [Option.some.injEq] at hst
            subst hst
            dsimp only
            omega
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hnp
        subst hnp
        rcases cEnum_drain_pl pl1 (2 + (d + 1)) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (hto (Terminates.advance hst ht))
        · exact Or.inr ⟨m', fun h => hto (Terminates.advance hst (hrec h))⟩

theorem cEnumHalts_of_cGB2Inconsistent (hinc : CGB2Inconsistent) : CEnumHalts := by
  rcases compile_cGB2Proof hinc with ⟨wproof, _, hrun_proof⟩
  let w_main : List CCmd := wproof ++ cWordPA ++ [.shift, .shift]
  let w_reset : List CCmd := [.shift, .shift, .shift, .shift, .shift, .mp 0] ++ w_main
  let N : Nat := cWrapCmd (.ax 0 1 0) (cEncodeWordAt 0 w_reset)
  have hN_ge : 2 ≤ N := left_le_cPair 2 _
  -- The fresh-stage SHIFT leaves the encoded tail N + 1, so its next code is N.
  rcases cEnum_reaches_or_halts (N + 1) (by omega) with hhalt | ⟨beforeShift, hto⟩
  · exact hhalt
  · apply hto
    cases hs : cStepCmd .shift beforeShift with
    | none =>
      apply Terminates.stop
      simp [cEnumStep, cStepPl, cDecodeStep, cFst_cPair, cSnd_cPair, hs]
    | some m₀ =>
      have hfirst : cEnumStep ⟨N + 1, 0, beforeShift⟩ =
          some ⟨N + 2, N + 1, m₀⟩ := by
        simp [cEnumStep, cStepPl, cDecodeStep, cFst_cPair, cSnd_cPair, hs]
      refine Terminates.advance hfirst ?_
      let m_ax : CMem :=
        ⟨if 0 ≠ m₀.d + 1 ∧ 0 ≠ m₀.h + 0 then cAxG 0 (m₀.d + 1) (m₀.h + 0) else 0,
          cPair (cAxA16 0 (m₀.d + 1) (m₀.h + 0))
            (cPair (cAxA5' 0 (m₀.d + 1) (m₀.h + 0))
              (cPair (cAxA2 (m₀.d + 1) (m₀.h + 0))
                (cPair (cAxA7 0 (m₀.d + 1) (m₀.h + 0) m₀.d)
                  (cPair (cQ m₀.d m₀.h) (cPair m₀.t m₀.w))))),
          0, 0⟩
      have hstep0 : cEnumStep ⟨N + 2, N + 1, m₀⟩ = some ⟨N + 2, cEncodeWordAt 0 w_reset, m_ax⟩ := by
        have hne : (0 : Nat) ≠ m₀.d + 1 := by omega
        unfold cEnumStep cStepPl
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, N, cDecodeStep_wrapCmd, cStepCmd, hne]; rfl
      refine Terminates.advance hstep0 ?_
      refine terminates_of_cRunCmds_none w_reset (N + 2) m_ax ?_
      rcases hrun_proof (cPair m₀.t m₀.w) with ⟨W', h', _, hpr⟩
      have hhalt_end : cRunCmds [.shift, .shift] ⟨0, cPair 1 W', 0, 0⟩ = none := by
        simp [cRunCmds, cStepCmd]
      have hmain_none : cRunCmds w_main ⟨0, cPair m₀.t m₀.w, 0, 0⟩ = none := by
        have h1 : TailOk (wproof ++ cWordPA) ⟨0, cPair m₀.t m₀.w, 0, 0⟩ ⟨0, cPair 1 W', 0, 0⟩ :=
          tailOk_trans hpr (cWordPA_ok 1 W' 0 h')
        exact tailOk_none_of_append h1 hhalt_end
      have hpre_ok : TailOk [.shift, .shift, .shift, .shift, .shift, .mp 0] m_ax
          ⟨0, cPair m₀.t m₀.w, 0, 0⟩ := by
        refine tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
          (tailOk_shift_step (tailOk_shift_step ?_))))
        exact tailOk_cons_some (by simp [cStepCmd, cQ_ne_cI]) (tailOk_nil _)
      exact tailOk_none_of_append hpre_ok hmain_none

theorem cEnumHalts_iff_cGB2Inconsistent : CEnumHalts ↔ CGB2Inconsistent :=
  ⟨cGB2Inconsistent_of_cEnumHalts, cEnumHalts_of_cGB2Inconsistent⟩

/-- info: 'Turing.Calculus.CGB2.cEnumHalts_iff_cGB2Inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cEnumHalts_iff_cGB2Inconsistent

end Turing.Calculus.CGB2
