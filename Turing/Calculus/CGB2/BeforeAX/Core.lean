/-
The invariant and proof-word methods are adapted from Turing.Calculus.CGB2.Enumerator.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the retained notice.
-/
module
public import Turing.Calculus.CGB2.Enumerator
@[expose] public section

/-! # The four-axiom prefix at the original AX entry

This file proves the command and parser invariants for a parameterized
four-axiom prefix. Physical-machine simulation and the meaning of the
added axioms belong to the consumer.
All four codes are parameters, so the results apply to arbitrary incoming
register values without reducing the enormous Cantor-encoded formulas.
-/

namespace Turing.Calculus.CGB2.BeforeAX

open Turing.Calculus.CGB2
open Turing.Machine.Simulation (Terminates)

structure ExtraAxioms where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat

/-- The original calculus extended by precisely four specified numerical axioms. -/
inductive Derives (E : ExtraAxioms) : Nat → Prop
  | base {p : Nat} : CGB2Proof p → Derives E p
  | first : Derives E E.first
  | second : Derives E E.second
  | third : Derives E E.third
  | fourth : Derives E E.fourth
  | mp {a b : Nat} : Derives E (cI a b) → Derives E a → Derives E b
  | gen (x : Nat) {a : Nat} : Derives E a → Derives E (cQ x a)

def Inconsistent (E : ExtraAxioms) : Prop := Derives E 1
def Consistent (E : ExtraAxioms) : Prop := ¬ Inconsistent E

/-- Exact effect asserted for the separately verified literal constructor.
The depth and hypothesis fields are preserved, as are the old top and stack
under the four added entries. -/
def prepend (E : ExtraAxioms) (m : CMem) : CMem :=
  ⟨E.fourth, cPair E.third (cPair E.second (cPair E.first (cPair m.t m.w))), m.d, m.h⟩

def stepCmd (E : ExtraAxioms) (cmd : CCmd) (m : CMem) : Option CMem :=
  match cmd with
  | .ax a x y => cStepCmd (.ax a x y) (prepend E m)
  | _ => cStepCmd cmd m

/-- The parser retains the original state-dependent extra operand of AX. -/
def stepPl (E : ExtraAxioms) (code : Nat) (m : CMem) : Option (Nat × CMem) :=
  let dec := cDecodeStep code
  match dec.1 with
  | .ax a x y =>
    match stepCmd E (.ax a x y) m with
    | none => none
    | some out =>
      if a = m.d + x then some (cSnd dec.2, ⟨0, out.w, cFst dec.2, 0⟩)
      else some (dec.2, out)
  | cmd =>
    match stepCmd E cmd m with
    | none => none
    | some out => some (dec.2, out)

/-- Parsing changes the residual word and, in one AX case, resets the
auxiliary registers. Separating this total operation lets every parser proof
reuse the command's single execution result. -/
def parsedOutput (cmd : CCmd) (tail : Nat) (m out : CMem) : Nat × CMem :=
  match cmd with
  | .ax a x _ =>
    if a = m.d + x then (cSnd tail, ⟨0, out.w, cFst tail, 0⟩) else (tail, out)
  | _ => (tail, out)

theorem stepPl_eq_map (E : ExtraAxioms) (code : Nat) (m : CMem) :
    stepPl E code m = (stepCmd E (cDecodeStep code).1 m).map
      (parsedOutput (cDecodeStep code).1 (cDecodeStep code).2 m) := by
  cases hd : (cDecodeStep code).1 <;>
    simp only [stepPl, hd] <;>
    cases stepCmd E _ m <;> simp only [Option.map, parsedOutput] <;>
    first | rfl | (split <;> rfl)

def enumStep (E : ExtraAxioms) (st : CStore) : Option CStore :=
  let np := if st.pl = 0 then st.np + 1 else st.np
  let code := if st.pl = 0 then cPair 0 st.np else st.pl - 1
  match stepPl E code st.mem with
  | none => none
  | some (pl, mem) => some ⟨np, pl, mem⟩

theorem enumStep_eq_map (E : ExtraAxioms) (st : CStore) :
    enumStep E st =
      (stepPl E (if st.pl = 0 then cPair 0 st.np else st.pl - 1) st.mem).map
        (fun result => ⟨if st.pl = 0 then st.np + 1 else st.np, result.1, result.2⟩) := by
  unfold enumStep
  dsimp only
  cases stepPl E _ st.mem <;> rfl

def EnumeratorHalts (E : ExtraAxioms) : Prop := Terminates (enumStep E) cInitStore

inductive StackValid (E : ExtraAxioms) : Nat → Prop
  | zero : StackValid E 0
  | pair {x w : Nat} : Derives E x → StackValid E w → StackValid E (cPair x w)

def MemoryValid (E : ExtraAxioms) (m : CMem) : Prop :=
  Derives E m.t ∧ Derives E m.h ∧ StackValid E m.w

variable {E : ExtraAxioms}

theorem StackValid.unpair {w : Nat} (hw : StackValid E w) :
    Derives E (cFst w) ∧ StackValid E (cSnd w) := by
  cases hw with
  | zero =>
    have hz : cPair 0 0 = 0 := rfl
    rw [← hz, cFst_cPair, cSnd_cPair]
    exact ⟨.base .ax0, .zero⟩
  | pair hx hw =>
    rw [cFst_cPair, cSnd_cPair]
    exact ⟨hx, hw⟩

theorem prefix_preserves {m : CMem} (h : MemoryValid E m) : MemoryValid E (prepend E m) :=
  ⟨.fourth, h.2.1, .pair .third (.pair .second (.pair .first (.pair h.1 h.2.2)))⟩

/-- The old command implementation remains sound for the extended derivability predicate. -/
theorem old_step_preserves {cmd : CCmd} {m out : CMem}
    (hm : MemoryValid E m) (hs : cStepCmd cmd m = some out) : MemoryValid E out := by
  rcases hm with ⟨ht, hh, hw⟩
  cases cmd with
  | shift =>
    simp only [cStepCmd] at hs
    by_cases h1 : m.t + m.h = 1
    · rw [ite_eq_left h1] at hs; cases hs
    · rw [ite_eq_right h1] at hs
      cases Option.some.inj hs
      exact ⟨hh, hw.unpair.1, hw.unpair.2⟩
  | mp x =>
    simp only [cStepCmd] at hs
    by_cases heq : m.h = cI m.t (m.d + x)
    · rw [ite_eq_left heq] at hs
      cases Option.some.inj hs
      exact ⟨.mp (heq ▸ hh) ht, .base .ax0, .pair (.base .ax0) hw⟩
    · rw [ite_eq_right heq] at hs
      cases Option.some.inj hs
      exact ⟨.base .ax0, .base .ax0, hw⟩
  | ax a x y =>
    simp only [cStepCmd, Option.some.injEq] at hs
    subst hs
    have hw0 := StackValid.pair ht hw
    have hw1 := StackValid.pair (Derives.gen m.d hh) hw0
    have hw2 := StackValid.pair
      (Derives.base (CGB2Proof.axA7 a (m.d + x) (m.h + y) m.d (Nat.le_add_right m.d x))) hw1
    have hw3 := StackValid.pair (Derives.base (CGB2Proof.axA2 (m.d + x) (m.h + y))) hw2
    have hw4 := StackValid.pair (Derives.base (CGB2Proof.axA5' a (m.d + x) (m.h + y))) hw3
    have hw5 := StackValid.pair (Derives.base (CGB2Proof.axA16 a (m.d + x) (m.h + y))) hw4
    refine ⟨?_, .base .ax0, hw5⟩
    by_cases hne : a ≠ m.d + x ∧ a ≠ m.h + y
    · rw [ite_eq_left hne]
      exact .base (CGB2Proof.axG a (m.d + x) (m.h + y) hne.1 hne.2)
    · rw [ite_eq_right hne]; exact .base .ax0

theorem step_preserves {cmd : CCmd} {m out : CMem}
    (hm : MemoryValid E m) (hs : stepCmd E cmd m = some out) : MemoryValid E out := by
  cases cmd with
  | shift => exact old_step_preserves (cmd := .shift) hm hs
  | mp x => exact old_step_preserves (cmd := .mp x) hm hs
  | ax a x y => exact old_step_preserves (cmd := .ax a x y) (prefix_preserves hm) hs

theorem old_halt_inconsistent {cmd : CCmd} {m : CMem}
    (hm : MemoryValid E m) (hs : cStepCmd cmd m = none) : Inconsistent E := by
  rcases hm with ⟨ht, hh, _⟩
  cases cmd with
  | shift =>
    simp only [cStepCmd] at hs
    by_cases heq : m.t + m.h = 1
    · have h1 : m.t = 1 ∨ m.h = 1 := by omega
      rcases h1 with h | h
      · change Derives E 1; rwa [← h]
      · change Derives E 1; rwa [← h]
    · rw [ite_eq_right heq] at hs; cases hs
  | mp x =>
    simp only [cStepCmd] at hs
    split at hs <;> cases hs
  | ax a x y => cases hs

theorem halt_inconsistent {cmd : CCmd} {m : CMem}
    (hm : MemoryValid E m) (hs : stepCmd E cmd m = none) : Inconsistent E := by
  cases cmd with
  | shift => exact old_halt_inconsistent (cmd := .shift) hm hs
  | mp x => exact old_halt_inconsistent (cmd := .mp x) hm hs
  | ax a x y => exact old_halt_inconsistent (cmd := .ax a x y) (prefix_preserves hm) hs

theorem parsedOutput_preserves {cmd : CCmd} {tail : Nat} {m out : CMem}
    (valid : MemoryValid E out) : MemoryValid E (parsedOutput cmd tail m out).2 := by
  cases cmd with
  | shift | mp => exact valid
  | ax a x y =>
    simp only [parsedOutput]
    split
    · exact ⟨.base .ax0, .base .ax0, valid.2.2⟩
    · exact valid

theorem parsed_preserves {code pl : Nat} {m out : CMem}
    (hm : MemoryValid E m) (hs : stepPl E code m = some (pl, out)) : MemoryValid E out := by
  rw [stepPl_eq_map, Option.map_eq_some_iff] at hs
  obtain ⟨result, ran, output⟩ := hs
  have valid := parsedOutput_preserves (m := m) (cmd := (cDecodeStep code).1)
    (tail := (cDecodeStep code).2) (step_preserves hm ran)
  simpa only [output] using valid

theorem parsed_halt_inconsistent {code : Nat} {m : CMem}
    (hm : MemoryValid E m) (hs : stepPl E code m = none) : Inconsistent E := by
  rw [stepPl_eq_map, Option.map_eq_none_iff] at hs
  exact halt_inconsistent hm hs

/-- Soundness of the entire exhaustive search, for any four added axioms. -/
theorem inconsistent_of_enumeratorHalts (h : EnumeratorHalts E) : Inconsistent E := by
  have aux : ∀ st : CStore, Terminates (enumStep E) st → MemoryValid E st.mem → Inconsistent E := by
    intro st terminated
    induction terminated with
    | @stop s hs =>
      intro valid
      unfold enumStep at hs; dsimp only at hs
      cases hc : stepPl E (if s.pl = 0 then cPair 0 s.np else s.pl - 1) s.mem with
      | none => exact parsed_halt_inconsistent valid hc
      | some result =>
        rcases result with ⟨pl, mem⟩
        rw [hc] at hs; cases hs
    | @advance s s' hs _ ih =>
      intro valid
      unfold enumStep at hs; dsimp only at hs
      cases hc : stepPl E (if s.pl = 0 then cPair 0 s.np else s.pl - 1) s.mem with
      | none => rw [hc] at hs; cases hs
      | some result =>
        rcases result with ⟨pl, mem⟩
        rw [hc] at hs
        cases Option.some.inj hs
        exact ih (parsed_preserves valid hc)
  exact aux cInitStore h ⟨.base .ax0, .base .ax0, .zero⟩

theorem enumerator_nonhalting_of_consistent (h : Consistent E) : ¬ EnumeratorHalts E :=
  fun stopped => h (inconsistent_of_enumeratorHalts stopped)

end Turing.Calculus.CGB2.BeforeAX
