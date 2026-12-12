module

public import Turing.Logic.BinaryHaltingFormula
public import Turing.Machine.Binary.StateEncoding
public import Turing.Machine.Binary.TapeEncoding
public import Turing.Machine.Binary.Zipper

open Turing.Logic.Membership

/-! Reusable endpoints for closed binary history sentences. The configuration
records the tape relative to the head, as in the native tape semantics. -/

@[expose] public section

namespace Turing.SetTheory.Arithmetic

open Turing.Logic.FirstOrder
open Turing.Machine.Binary Turing.Machine.Binary.TapeEncoding

variable {Q : Type*} {V : Type u}

/-- The state and both tape stacks of a specified starting zipper. -/
def ZipperStart (E : V → V → Prop) (code : Q ↪ Nat) (start : Zipper Q)
    (c : Turing.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  Numeral E (code start.state) c.state ∧
  Numeral E (packHalf start.project.tape.left) c.left ∧
  Numeral E (packHalf start.project.tape.right₀) c.right

/-- Observe a state irrespective of the tape or whether another step is defined. -/
def StateObservation (E : V → V → Prop) (code : Q ↪ Nat) (state : Q)
    (c : Turing.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  Numeral E (code state) c.state

end Turing.SetTheory.Arithmetic

namespace Turing.Logic.Membership.UncheckedSetFormula

open Turing.Machine.Binary Turing.Machine.Binary.TapeEncoding
open Turing.SetTheory.Arithmetic

variable {Q : Type*}

/-- Compile the exact state and head-relative tape of a finite input. -/
def zipperStart (code : Q ↪ Nat) (start : Zipper Q) (c : Levels) : UncheckedSetFormula :=
  both (numeral (code start.state) c.state)
    (both (numeral (packHalf start.project.tape.left) c.left)
      (numeral (packHalf start.project.tape.right₀) c.right))

def observeState (code : Q ↪ Nat) (state : Q) (c : Levels) : UncheckedSetFormula :=
  numeral (code state) c.state

theorem scope_zipperStart (code : Q ↪ Nat) (start : Zipper Q) {d : Nat} {c : Levels}
    (hc : inScope d c) : Scoped d (zipperStart code start c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  simp only [zipperStart, scope_both, scope_numeral _ hq, scope_numeral _ hl, scope_numeral _ hr,
    and_self]

theorem scope_observeState (code : Q ↪ Nat) (state : Q) {d : Nat} {c : Levels}
    (hc : inScope d c) : Scoped d (observeState code state c) :=
  scope_numeral _ hc.1

theorem holds_zipperStart (code : Q ↪ Nat) (start : Zipper Q)
    {V : Type u} {E : V → V → Prop} {d : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hc : inScope d c) :
    holds E (zipperStart code start c) d env default ↔ ZipperStart E code start (levelValue env c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  simp only [zipperStart, holds_both, holds_numeral _ hq, holds_numeral _ hl, holds_numeral _ hr,
    ZipperStart, levelValue]

theorem holds_observeState (code : Q ↪ Nat) (state : Q)
    {V : Type u} {E : V → V → Prop} {d : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hc : inScope d c) :
    holds E (observeState code state c) d env default ↔ StateObservation E code state (levelValue env c) :=
  holds_numeral _ hc.1

/-- A closed-history template using a finite input and a caller-supplied endpoint. -/
def binaryObservation (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) : Formula :=
  binaryHistory encoding.states encoding.code table (fun _ => zipperStart encoding.code start) terminal 0

theorem binaryObservation_closed (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) (scope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryObservation encoding table start terminal) :=
  binaryHistory_closed encoding.states encoding.code table _ terminal
    (fun _ hc => scope_zipperStart encoding.code start hc) scope

theorem eval_binaryObservation (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) (scope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V)
    (stops : Turing.Logic.FirstOrder.Internal.Configuration V → Prop)
    (semantics : ∀ {d c env default}, inScope d c →
      (holds E (terminal c) d env default ↔ stops (levelValue env c))) :
    eval E (binaryObservation encoding table start terminal) valuation ↔
      HaltingHistory E (BinaryStep E encoding.code table) (fun _ => ZipperStart E encoding.code start) stops :=
  eval_binaryHistory encoding.states encoding.code table encoding.covers _ terminal
    (fun _ hc => scope_zipperStart encoding.code start hc) scope E valuation _ stops
    (fun _ hc => holds_zipperStart encoding.code start hc) semantics

end Turing.Logic.Membership.UncheckedSetFormula
