module

public import Turing.Logic.BinaryHistoryFormula
public import Turing.Machine.Binary.StateEncoding

open Turing.Logic.Membership

/-! Generate a closed membership sentence for halting from a blank tape. -/

@[expose] public section

namespace Turing.SetTheory.Arithmetic

open Turing.Logic.FirstOrder
open Turing.Machine.Binary (Transition)

variable {V : Type u} (E : V → V → Prop)

def BlankStart (start : Nat) (zero : V) (c : Turing.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  (if start = 0 then c.state = zero else Numeral E start c.state) ∧
    c.left = zero ∧ c.right = zero

/-- The current state and scanned bit select an undefined entry. -/
def MissingBinaryRow {Q : Type*} (code : Q ↪ Nat) (table : Transition Q)
    (c : Turing.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  ∃ q b tail, table q b = none ∧ Numeral E (code q) c.state ∧ BitCons E b tail c.right

end Turing.SetTheory.Arithmetic

namespace Turing.Logic.Membership.UncheckedSetFormula

open Turing.SetTheory.Arithmetic
open Turing.Machine.Binary (Transition StateEncoding)

variable {Q : Type*} (states : List Q) (code : Q ↪ Nat) (table : Transition Q)

/-- The initial stacks are the time-zero object. A zero start code uses that object directly. -/
def blankStart (start z : Nat) (c : Levels) : UncheckedSetFormula :=
  allOf [if start = 0 then eq c.state z else numeral start c.state,
    eq c.left z, eq c.right z]

/-- Enumerate undefined entries in state order, with false before true. -/
def missingRows : List (Q × Bool) :=
  (states.flatMap fun q => [false, true].map fun b => (q, b)).filter fun (q, b) =>
    (table q b).isNone

private theorem mem_missingRows (covers : ∀ q, q ∈ states) (q : Q) (b : Bool) :
    (q, b) ∈ missingRows states table ↔ table q b = none := by
  cases b <;> simp [missingRows, covers]

def missingRow (c : Levels) (arm : Q × Bool) : UncheckedSetFormula :=
  someSet fun tail => both (numeral (code arm.1) c.state) (bitCons arm.2 tail c.right)

/-- Disjoin the state and scanned-symbol tests for undefined entries. -/
def missingRowFormula (c : Levels) : UncheckedSetFormula :=
  anyOf ((missingRows states table).map (missingRow code c))

theorem scope_blankStart (start : Nat) {d z : Nat} {c : Levels}
    (hz : z < d) (hc : inScope d c) : Scoped d (blankStart start z c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  by_cases h : start = 0 <;>
    simp (disch := assumption) only [blankStart, h, ite_true, ite_false, allOf, scope_both,
      scope_eq, scope_numeral, scope_neg, scope_falsity, and_true]

theorem scope_missingRowFormula {d : Nat} {c : Levels} (hc : inScope d c) :
    Scoped d (missingRowFormula states code table c) := by
  obtain ⟨hq, _, hr⟩ := hc
  simp only [missingRowFormula, scope_anyOf, List.forall_mem_map]
  intro arm _
  simp (disch := omega) only [missingRow, scope_someSet, scope_both, scope_numeral,
    scope_bitCons, and_self]

theorem holds_blankStart (start : Nat) {V : Type u} {E : V → V → Prop}
    {d z : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hz : z < d) (hc : inScope d c) :
    holds E (blankStart start z c) d env default ↔ BlankStart E start (env z) (levelValue env c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  by_cases h : start = 0 <;>
    simp (disch := assumption) only [blankStart, BlankStart, h, ite_true, ite_false, allOf,
      holds_both, holds_eq, holds_numeral, holds_neg, holds_falsity, not_false_eq_true,
      and_true, levelValue]

theorem holds_missingRowFormula (covers : ∀ q, q ∈ states)
    {V : Type u} {E : V → V → Prop} {d : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hc : inScope d c) :
    holds E (missingRowFormula states code table c) d env default ↔
      MissingBinaryRow E code table (levelValue env c) := by
  obtain ⟨hq, _, hr⟩ := hc
  rw [missingRowFormula, holds_anyOf_map]
  simp (disch := omega) only [Prod.exists, mem_missingRows states table covers, missingRow,
    holds_someSet, holds_both, holds_numeral, holds_bitCons, Turing.Store.get_set, Turing.Store.get_set_other,
    MissingBinaryRow, levelValue, ← exists_and_left]

/-- Compile the start label and partial table. Only undefined rows contribute
disjuncts to the terminal predicate. -/
def binaryHalting (labels : StateEncoding Q) (table : Transition Q) (start : Q) : Formula :=
  binaryHistory labels.states labels.code table (blankStart (labels.code start))
    (missingRowFormula labels.states labels.code table) 0

theorem binaryHalting_closed (labels : StateEncoding Q) (table : Transition Q) (start : Q) :
    Closed (binaryHalting labels table start) :=
  binaryHistory_closed labels.states labels.code table _ _
    (scope_blankStart (labels.code start)) (scope_missingRowFormula labels.states labels.code table)

theorem eval_binaryHalting (labels : StateEncoding Q) (table : Transition Q) (start : Q)
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V) :
    eval E (binaryHalting labels table start) valuation ↔
      HaltingHistory E (BinaryStep E labels.code table)
        (BlankStart E (labels.code start)) (MissingBinaryRow E labels.code table) :=
  eval_binaryHistory labels.states labels.code table labels.covers (blankStart (labels.code start))
    (missingRowFormula labels.states labels.code table) (scope_blankStart (labels.code start))
    (scope_missingRowFormula labels.states labels.code table) E valuation _ _
    (holds_blankStart (labels.code start))
    (holds_missingRowFormula labels.states labels.code table labels.covers)

def finBinaryHalting {n : Nat} (table : Transition (Fin n)) (start : Fin n) : Formula :=
  binaryHalting (.fin n) table start

theorem finBinaryHalting_closed {n : Nat} (table : Transition (Fin n)) (start : Fin n) :
    Closed (finBinaryHalting table start) :=
  binaryHalting_closed (.fin n) table start

theorem eval_finBinaryHalting {n : Nat} (table : Transition (Fin n)) (start : Fin n)
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V) :
    eval E (finBinaryHalting table start) valuation ↔
      HaltingHistory E (BinaryStep E Fin.valEmbedding table)
        (BlankStart E start.val) (MissingBinaryRow E Fin.valEmbedding table) :=
  eval_binaryHalting (.fin n) table start E valuation

end Turing.Logic.Membership.UncheckedSetFormula
