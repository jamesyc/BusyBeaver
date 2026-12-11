module

public import Turing.Logic.TapeFormulas
public import Turing.SetTheory.BinaryHistory
public import Mathlib.Data.Fin.Embedding

open Turing.Logic.Membership

/-! A finite partial table and two membership predicates compile to a closed
sentence about model-internal time and tape stacks. -/

@[expose] public section

namespace Turing.Logic.Membership.UncheckedSetFormula

open Turing.SetTheory.Arithmetic
open Turing.Machine.Binary (Transition)

/-- A successful row tests its source state and scanned bit, then performs
its write and move. The destination code may be outside the source states. -/
def successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    (s t : Levels) : UncheckedSetFormula :=
  both (numeral source s.state) (move read write right next s t)

theorem scope_successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (successfulRow source read write right next s t) :=
  (scope_both _ _ _).mpr ⟨scope_numeral _ hs.1, scope_move _ _ _ _ hs ht⟩

theorem holds_successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    {V : Type u} {E : V → V → Prop} {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (successfulRow source read write right next s t) d env default ↔
      Numeral E source (levelValue env s).state ∧
        Turing.Logic.FirstOrder.Internal.Move E read write right next (levelValue env s) (levelValue env t) := by
  simp only [successfulRow, holds_both, holds_numeral _ hs.1, holds_move _ _ _ _ hs ht, levelValue]

variable {Q : Type} (states : List Q) (code : Q ↪ Nat) (table : Transition Q)

/-- List transitions in input enumeration order, with false before true. An
undefined table entry contributes falsity to the disjunction. -/
def binaryStep (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => anyOf ([false, true].map fun read =>
    match table q read with
    | none => falsity
    | some a => successfulRow (code q) read a.write
        (match a.direction with | .right => true | .left => false) (code a.next) s t))

theorem scope_binaryStep {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (binaryStep states code table s t) := by
  simp only [binaryStep, scope_anyOf, List.forall_mem_map]
  intro q _ read _
  cases table q read with
  | none => exact scope_falsity d
  | some a => exact scope_successfulRow _ _ _ _ _ hs ht

theorem holds_anyOf_map {A : Type} (xs : List A) (f : A → UncheckedSetFormula)
    {V : Type u} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V} :
    holds E (anyOf (xs.map f)) d env default ↔ ∃ a ∈ xs, holds E (f a) d env default := by
  induction xs with
  | nil => simp [anyOf, holds_falsity]
  | cons a xs ih => simp [anyOf, holds_either, ih]

theorem holds_binaryStep (covers : ∀ q, q ∈ states) {V : Type u} {E : V → V → Prop}
    {s t : Levels} {d : Nat} {env : Nat → V} {default : V}
    (hs : inScope d s) (ht : inScope d t) :
    holds E (binaryStep states code table s t) d env default ↔
      BinaryStep E code table (levelValue env s) (levelValue env t) := by
  have bits (read : Bool) : read ∈ [false, true] := by cases read <;> decide
  simp only [binaryStep, holds_anyOf_map, covers, bits, true_and, BinaryStep]
  apply exists_congr
  intro q
  apply exists_congr
  intro read
  cases entry : table q read with
  | none => simp [holds_falsity]
  | some a =>
    rcases a with ⟨write, direction, next⟩
    cases direction <;> simp [holds_successfulRow _ _ _ _ _ hs ht]

/-- Read all three configuration coordinates at one time in the history. -/
def atConfiguration (graphs : Levels) (time : Nat) (body : Levels → UncheckedSetFormula) : UncheckedSetFormula :=
  someConfig fun c => allOf [graphValue graphs.state time c.state,
    graphValue graphs.left time c.left, graphValue graphs.right time c.right, body c]

/-- There are graph values for the initial configuration at zero, an edge
between each time and its successor up to the last time, and a terminal
configuration at the last time. The initial template also receives zero. -/
def binaryHistory (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) :
    UncheckedSetFormula :=
  someSet fun k => someSet fun dom => someSet fun z => someConfig fun graphs =>
    allOf [natObject k, successor k dom, empty z,
      functionOn graphs.state dom, functionOn graphs.left dom, functionOn graphs.right dom,
      atConfiguration graphs z (initial z),
      eachIn k fun i => someSet fun j => both (successor i j)
        (atConfiguration graphs i fun s =>
          atConfiguration graphs j fun t => binaryStep states code table s t),
      atConfiguration graphs k terminal]

theorem binaryHistory_closed (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryHistory states code table initial terminal 0) := by
  change Scoped 0 (binaryHistory states code table initial terminal)
  simp (disch := first | decide | (unfold inScope; decide)) only [binaryHistory, atConfiguration, someConfig, allOf,
    scope_someSet, scope_both, scope_eachIn, scope_natObject, scope_successor, scope_empty,
    scope_functionOn, scope_graphValue, scope_neg, scope_falsity, initialScope,
    terminalScope, scope_binaryStep states code table, and_self]

theorem eval_binaryHistory (covers : ∀ q, q ∈ states)
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V)
    (starts : V → Turing.Logic.FirstOrder.Internal.Configuration V → Prop)
    (stops : Turing.Logic.FirstOrder.Internal.Configuration V → Prop)
    (initialSemantics : ∀ {d z c env default}, z < d → inScope d c →
      (holds E (initial z c) d env default ↔ starts (env z) (levelValue env c)))
    (terminalSemantics : ∀ {d c env default}, inScope d c →
      (holds E (terminal c) d env default ↔ stops (levelValue env c))) :
    eval E (binaryHistory states code table initial terminal 0) valuation ↔
      HaltingHistory E (BinaryStep E code table) starts stops := by
  rw [eval_levels (default := valuation 0) _
    (binaryHistory_closed states code table initial terminal initialScope terminalScope)]
  simp (disch := first | decide | (unfold inScope; decide)) only [binaryHistory, atConfiguration, someConfig, allOf,
    holds_someSet, holds_both, holds_eachIn, holds_natObject, holds_successor, holds_empty,
    holds_functionOn, holds_graphValue, holds_neg, holds_falsity, not_false_eq_true, and_true,
    holds_binaryStep states code table covers, initialSemantics, terminalSemantics,
    levelValue, Turing.Store.get_set, Turing.Store.get_set_other, HaltingHistory, EdgeAt, ← exists_and_left]

/-- The standard enumeration and inclusion into naturals for finite labels. -/
def finBinaryHistory {n : Nat} (table : Transition (Fin n))
    (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) : Formula :=
  binaryHistory (List.finRange n) Fin.valEmbedding table initial terminal 0

end Turing.Logic.Membership.UncheckedSetFormula
