/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Turing.Calculus.CGB2.Codes
public import Turing.ClassicalProof.CGB2Iso

/-! Relate the native enumerator encoding to the named set-language calculus. -/

@[expose] public section

namespace Turing.Calculus.CGB2.Named

open Turing.ClassicalProof

/-- The Cantor-pair swapping involution on formula codes. -/
abbrev sw : Nat → Nat := CGB2Iso.sw

theorem sw_axA7_any (a d h u : Nat) :
    Turing.Calculus.CGB2.CGB2Proof (Turing.Calculus.CGB2.cAxA7 a d h u) :=
  CGB2Iso.sw_axA7_any a d h u

theorem logic_axA7_any (a d h u : Nat) : Turing.ClassicalProof.Named.CGB2Proof (Turing.ClassicalProof.Named.cAxA7 a d h u) :=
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

theorem sw_cI_sw (a b : Nat) : sw (Turing.Calculus.CGB2.cI a b) = Turing.ClassicalProof.Named.cI (sw a) (sw b) :=
  CGB2Iso.sw_cI_sw a b

theorem sw_cQ_sw (x a : Nat) : sw (Turing.Calculus.CGB2.cQ x a) = Turing.ClassicalProof.Named.cQ (sw x) (sw a) :=
  CGB2Iso.sw_cQ_sw x a

theorem sw_cM_sw (a b : Nat) : sw (Turing.Calculus.CGB2.cM a b) = Turing.ClassicalProof.Named.cM (sw a) (sw b) :=
  CGB2Iso.sw_cM_sw a b

theorem sw_cE_sw (a b : Nat) : sw (Turing.Calculus.CGB2.cE a b) = Turing.ClassicalProof.Named.cE (sw a) (sw b) :=
  CGB2Iso.sw_cE_sw a b

theorem sw_cI (a b : Nat) : sw (Turing.ClassicalProof.Named.cI a b) = Turing.Calculus.CGB2.cI (sw a) (sw b) :=
  CGB2Iso.sw_cI a b

theorem sw_cQ (x a : Nat) : sw (Turing.ClassicalProof.Named.cQ x a) = Turing.Calculus.CGB2.cQ (sw x) (sw a) :=
  CGB2Iso.sw_cQ x a

theorem sw_cM (a b : Nat) : sw (Turing.ClassicalProof.Named.cM a b) = Turing.Calculus.CGB2.cM (sw a) (sw b) :=
  CGB2Iso.sw_cM a b

theorem sw_cE (a b : Nat) : sw (Turing.ClassicalProof.Named.cE a b) = Turing.Calculus.CGB2.cE (sw a) (sw b) :=
  CGB2Iso.sw_cE a b

theorem logic_of_sw {n : Nat} (hp : Turing.Calculus.CGB2.CGB2Proof n) :
    Turing.ClassicalProof.Named.CGB2Proof (sw n) :=
  CGB2Iso.logic_of_sw hp

theorem sw_of_logic {n : Nat} (hp : Turing.ClassicalProof.Named.CGB2Proof n) :
    Turing.Calculus.CGB2.CGB2Proof (sw n) :=
  CGB2Iso.sw_of_logic hp

theorem cGB2Inconsistent_iff :
    Turing.Calculus.CGB2.CGB2Inconsistent ↔ Turing.ClassicalProof.Named.CGB2Inconsistent :=
  CGB2Iso.cGB2Inconsistent_iff

/-- info: 'Turing.Calculus.CGB2.Named.cGB2Inconsistent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cGB2Inconsistent_iff

end Turing.Calculus.CGB2.Named
