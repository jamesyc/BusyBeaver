module
import Turing.Calculus.CGB2.BeforeAX.Completeness

open Turing.Calculus.CGB2 Turing.Calculus.CGB2.BeforeAX

private def emptyPrefix : ExtraAxioms Nat := ⟨[]⟩
private def twoPrefix : ExtraAxioms Nat := ⟨[0, 0]⟩

example (m : CMem) : prepend emptyPrefix m = m := rfl

example {p : Nat} : Derives emptyPrefix p ↔ CGB2Proof p := by
  constructor
  · intro proof
    induction proof with
    | base proof => exact proof
    | «axiom» member => simp [emptyPrefix] at member
    | mp _ _ left right => exact .mp left right
    | gen d _ previous => exact .gen d previous
  · exact Derives.base

private def twoResetWord : List CCmd :=
  [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .mp 0]

private def twoReset : Reset twoPrefix :=
  Reset.ofSuffix [] 0 0 rfl (by simp [cI])

example : twoReset.word = twoResetWord := rfl

example : EnumeratorHalts twoPrefix ↔ Inconsistent twoPrefix :=
  enumeratorHalts_iff_inconsistent twoReset

example (a b c d e : Nat) : Compiles (⟨[a, b, c, d, e]⟩ : ExtraAxioms Nat) e :=
  compiles_axiom (by simp)

example (t x w d h : Nat) :
    TailOk emptyPrefix (popWord emptyPrefix) ⟨t, cPair x w, d, h⟩ ⟨t, w, 0, x⟩ :=
  popWord_ok t x w d h
