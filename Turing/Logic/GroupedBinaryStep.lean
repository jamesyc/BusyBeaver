module
public import Turing.Logic.BinaryHistoryFormula

open Turing.Logic.Membership

/-! A table lookup that emits the source numeral once per state, outside its two
read branches. This is an alternative encoding of the same membership relation. -/
@[expose] public section
namespace Turing.Logic.Membership.UncheckedSetFormula

open Turing.Machine.Binary
open Turing.SetTheory.Arithmetic
variable {Q : Type*}

def groupedBinaryStep (states : List Q) (code : Q ↪ Nat) (table : Transition Q)
    (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => both (numeral (code q) s.state)
    (anyOf ([false, true].map fun read =>
      match table q read with
      | none => falsity
      | some a => move read a.write (match a.direction with | .right => true | .left => false) (code a.next) s t)))

theorem scope_groupedBinaryStep (states : List Q) (code : Q ↪ Nat) (table : Transition Q)
    {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (groupedBinaryStep states code table s t) := by
  simp only [groupedBinaryStep, scope_anyOf, List.forall_mem_map, scope_both]
  intro q _
  refine ⟨scope_numeral _ hs.1, ?_⟩
  intro read _
  cases table q read with
  | none => exact scope_falsity _
  | some a => exact scope_move _ _ _ _ hs ht

theorem holds_groupedBinaryStep (states : List Q) (code : Q ↪ Nat) (table : Transition Q)
    (covers : ∀ q, q ∈ states) {V : Type u} {E : V → V → Prop}
    {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (groupedBinaryStep states code table s t) d env default ↔
      BinaryStep E code table (levelValue env s) (levelValue env t) := by
  have bits (read : Bool) : read ∈ [false, true] := by cases read <;> decide
  simp only [groupedBinaryStep, holds_anyOf_map, covers, true_and, holds_both,
    holds_numeral _ hs.1, bits, BinaryStep]
  apply exists_congr
  intro q
  rw [← exists_and_left]
  apply exists_congr
  intro read
  cases entry : table q read with
  | none => simp [holds_falsity]
  | some a =>
    rcases a with ⟨write, direction, next⟩
    cases direction <;> simp [holds_move _ _ _ _ hs ht, levelValue]

end Turing.Logic.Membership.UncheckedSetFormula
