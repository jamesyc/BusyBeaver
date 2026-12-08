/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Turing.Calculus.CGB2.Codes
public import Cryptids.Zf173.CGB2Iso

/-! Identify the native proof codes with the upstream enumerator codes, then reuse the
upstream translation to the calculus used by the ZF interpretation. -/

@[expose] public section

namespace TuringCryptids.CGB2

open ConjectureMachines.Zf173
open Turing.Calculus.CGB2 (CGB2Proof)

private theorem tri_eq (n : Nat) : Turing.Calculus.CGB2.tri n = CGB2Calc.tri n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Turing.Calculus.CGB2.tri_succ, CGB2Calc.tri_succ, ih]

private theorem pair_eq (x y : Nat) : Turing.Calculus.CGB2.cPair x y = CGB2Calc.cPair x y := by
  rw [Turing.Calculus.CGB2.cPair_as_tri, CGB2Calc.cPair, tri_eq]

private theorem cI_eq (a b : Nat) : Turing.Calculus.CGB2.cI a b = CGB2Calc.cI a b := by
  simp only [Turing.Calculus.CGB2.cI, CGB2Calc.cI, pair_eq]

private theorem cQ_eq (a b : Nat) : Turing.Calculus.CGB2.cQ a b = CGB2Calc.cQ a b := by
  simp only [Turing.Calculus.CGB2.cQ, CGB2Calc.cQ, pair_eq]

private theorem cM_eq (a b : Nat) : Turing.Calculus.CGB2.cM a b = CGB2Calc.cM a b := by
  simp only [Turing.Calculus.CGB2.cM, CGB2Calc.cM, pair_eq]

private theorem cE_eq (a b : Nat) : Turing.Calculus.CGB2.cE a b = CGB2Calc.cE a b := by
  simp only [Turing.Calculus.CGB2.cE, CGB2Calc.cE, pair_eq]

private theorem cAxA16_eq (a d h : Nat) :
    Turing.Calculus.CGB2.cAxA16 a d h = CGB2Calc.cAxA16 a d h := by
  simp only [Turing.Calculus.CGB2.cAxA16, CGB2Calc.cAxA16, cI_eq, cQ_eq]

private theorem cAxA5'_eq (a d h : Nat) :
    Turing.Calculus.CGB2.cAxA5' a d h = CGB2Calc.cAxA5' a d h := by
  simp only [Turing.Calculus.CGB2.cAxA5', CGB2Calc.cAxA5', cI_eq, cQ_eq]

private theorem cAxA2_eq (d h : Nat) :
    Turing.Calculus.CGB2.cAxA2 d h = CGB2Calc.cAxA2 d h := by
  simp only [Turing.Calculus.CGB2.cAxA2, CGB2Calc.cAxA2, cI_eq, cQ_eq, cE_eq]

private theorem cAxA7_eq (a d h u : Nat) :
    Turing.Calculus.CGB2.cAxA7 a d h u = CGB2Calc.cAxA7 a d h u := by
  simp only [Turing.Calculus.CGB2.cAxA7, CGB2Calc.cAxA7, cI_eq]

private theorem cAxG_eq (a d h : Nat) :
    Turing.Calculus.CGB2.cAxG a d h = CGB2Calc.cAxG a d h := by
  simp only [Turing.Calculus.CGB2.cAxG, CGB2Calc.cAxG, cI_eq, cQ_eq, cM_eq, cE_eq,
    Turing.Calculus.CGB2.cVMQ, CGB2Calc.cVMQ,
    Turing.Calculus.CGB2.cA34Q, CGB2Calc.cA34Q,
    Turing.Calculus.CGB2.cCoreQ, CGB2Calc.cCoreQ,
    Turing.Calculus.CGB2.cHB, CGB2Calc.cHB,
    Turing.Calculus.CGB2.cHP, CGB2Calc.cHP,
    Turing.Calculus.CGB2.cHS, CGB2Calc.cHS,
    Turing.Calculus.CGB2.cSubQ, CGB2Calc.cSubQ]

private theorem toCalc {n : Nat} (proof : CGB2Proof n) : CGB2Calc.CGB2Proof n := by
  induction proof with
  | ax0 => exact .ax0
  | axA16 a d h => rw [cAxA16_eq]; exact .axA16 a d h
  | axA5' a d h => rw [cAxA5'_eq]; exact .axA5' a d h
  | axA2 d h => rw [cAxA2_eq]; exact .axA2 d h
  | axA7 a d h u hu => rw [cAxA7_eq]; exact .axA7 a d h u hu
  | axG a d h had hah => rw [cAxG_eq]; exact .axG a d h had hah
  | mp _ _ ihImp ihArg =>
    rw [cI_eq] at ihImp
    exact .mp ihImp ihArg
  | gen d _ ih =>
    rw [cQ_eq]
    exact .gen d ih

private theorem fromCalc {n : Nat} (proof : CGB2Calc.CGB2Proof n) : CGB2Proof n := by
  induction proof with
  | ax0 => exact .ax0
  | axA16 a d h => rw [← cAxA16_eq]; exact .axA16 a d h
  | axA5' a d h => rw [← cAxA5'_eq]; exact .axA5' a d h
  | axA2 d h => rw [← cAxA2_eq]; exact .axA2 d h
  | axA7 a d h u hu => rw [← cAxA7_eq]; exact .axA7 a d h u hu
  | axG a d h had hah => rw [← cAxG_eq]; exact .axG a d h had hah
  | mp _ _ ihImp ihArg =>
    rw [← cI_eq] at ihImp
    exact .mp ihImp ihArg
  | gen d _ ih =>
    rw [← cQ_eq]
    exact .gen d ih

/-- The upstream Cantor-pair swapping involution on formula codes. -/
abbrev sw : Nat → Nat := CGB2Iso.sw

theorem sw_axA7_any (a d h u : Nat) :
    Turing.Calculus.CGB2.CGB2Proof (Turing.Calculus.CGB2.cAxA7 a d h u) :=
  fromCalc (by simpa only [cAxA7_eq] using CGB2Iso.sw_axA7_any a d h u)

theorem logic_axA7_any (a d h u : Nat) : Logic.CGB2Proof (Logic.cAxA7 a d h u) :=
  CGB2Iso.logic_axA7_any a d h u

theorem sw_lt4 {n : Nat} (h : n < 4) : sw n = n :=
  CGB2Iso.sw_lt4 h

theorem sw_zero : sw 0 = 0 :=
  CGB2Iso.sw_zero

theorem sw_one : sw 1 = 1 :=
  CGB2Iso.sw_one

theorem sw_two : sw 2 = 2 :=
  CGB2Iso.sw_two

theorem sw_invol (n : Nat) : sw (sw n) = n :=
  CGB2Iso.sw_invol n

theorem sw_inj {a b : Nat} (h : sw a = sw b) : a = b :=
  CGB2Iso.sw_inj h

theorem sw_cI_sw (a b : Nat) : sw (Turing.Calculus.CGB2.cI a b) = Logic.cI (sw a) (sw b) := by
  simpa only [cI_eq, sw] using CGB2Iso.sw_cI_sw a b

theorem sw_cQ_sw (x a : Nat) : sw (Turing.Calculus.CGB2.cQ x a) = Logic.cQ (sw x) (sw a) := by
  simpa only [cQ_eq, sw] using CGB2Iso.sw_cQ_sw x a

theorem sw_cM_sw (a b : Nat) : sw (Turing.Calculus.CGB2.cM a b) = Logic.cM (sw a) (sw b) := by
  simpa only [cM_eq, sw] using CGB2Iso.sw_cM_sw a b

theorem sw_cE_sw (a b : Nat) : sw (Turing.Calculus.CGB2.cE a b) = Logic.cE (sw a) (sw b) := by
  simpa only [cE_eq, sw] using CGB2Iso.sw_cE_sw a b

theorem sw_cI (a b : Nat) : sw (Logic.cI a b) = Turing.Calculus.CGB2.cI (sw a) (sw b) := by
  simpa only [cI_eq, sw] using CGB2Iso.sw_cI a b

theorem sw_cQ (x a : Nat) : sw (Logic.cQ x a) = Turing.Calculus.CGB2.cQ (sw x) (sw a) := by
  simpa only [cQ_eq, sw] using CGB2Iso.sw_cQ x a

theorem sw_cM (a b : Nat) : sw (Logic.cM a b) = Turing.Calculus.CGB2.cM (sw a) (sw b) := by
  simpa only [cM_eq, sw] using CGB2Iso.sw_cM a b

theorem sw_cE (a b : Nat) : sw (Logic.cE a b) = Turing.Calculus.CGB2.cE (sw a) (sw b) := by
  simpa only [cE_eq, sw] using CGB2Iso.sw_cE a b

theorem logic_of_sw {n : Nat} (hp : Turing.Calculus.CGB2.CGB2Proof n) :
    Logic.CGB2Proof (sw n) :=
  CGB2Iso.logic_of_sw (toCalc hp)

theorem sw_of_logic {n : Nat} (hp : Logic.CGB2Proof n) :
    Turing.Calculus.CGB2.CGB2Proof (sw n) :=
  fromCalc (CGB2Iso.sw_of_logic hp)

theorem cGB2Inconsistent_iff :
    Turing.Calculus.CGB2.CGB2Inconsistent ↔ Logic.CGB2Inconsistent :=
  (show Turing.Calculus.CGB2.CGB2Inconsistent ↔ CGB2Calc.CGB2Inconsistent
    from ⟨toCalc, fromCalc⟩).trans CGB2Iso.cGB2Inconsistent_iff

/-- info: 'TuringCryptids.CGB2.cGB2Inconsistent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cGB2Inconsistent_iff

end TuringCryptids.CGB2
