module

public import Turing.Logic.BinaryEndpoints
public import Turing.SetTheory.StandardBinaryHistory

/-! Interpret finite starts and terminal observations in the standard
membership structure and compare them with native execution. -/

@[expose] public section

namespace Turing.SetTheory.Standard

open Turing.Logic.FirstOrder Turing.Logic.FirstOrder.SetFormula
open Turing.SetTheory.Arithmetic
open Turing.Machine.Binary

variable {Q : Type}

theorem blankStart_iff (code : Q ↪ Nat) (start : Q) {zero : ZFSet.{0}} (hz : Empty memSet zero)
    (c : Internal.Configuration ZFSet.{0}) :
    BlankStart memSet (code start) zero c ↔ c = encodeZipper code (Zipper.blank start) := by
  obtain rfl := empty_eq hz
  rcases c with ⟨q, l, r⟩
  change ((if code start = 0 then q = natSet 0 else Numeral memSet (code start) q) ∧
    l = natSet 0 ∧ r = natSet 0) ↔
    (⟨q, l, r⟩ : Internal.Configuration ZFSet.{0}) = ⟨natSet (code start), natSet 0, natSet 0⟩
  have numeral_iff : Numeral memSet (code start) q ↔ q = natSet (code start) :=
    ⟨numeral_eq, fun h => h ▸ numeral_natSet (code start)⟩
  by_cases h : code start = 0 <;> simp [h, numeral_iff]

theorem zipperStart_iff (code : Q ↪ Nat) (start : Zipper Q) (c : Internal.Configuration ZFSet.{0}) :
    ZipperStart memSet code start c ↔ c = encodeZipper code start := by
  constructor
  · rcases c with ⟨q, l, r⟩
    rintro ⟨hq, hl, hr⟩
    rw [encodeZipper, encodeConfiguration, Internal.Configuration.mk.injEq]
    exact ⟨numeral_eq hq, numeral_eq hl, numeral_eq hr⟩
  · intro eq
    rw [eq]
    exact ⟨numeral_natSet _, numeral_natSet _, numeral_natSet _⟩

theorem stateObservation_iff (code : Q ↪ Nat) (state : Q) (c : Configuration Q) :
    StateObservation memSet code state (encodeConfiguration code c) ↔ c.state = state := by
  constructor
  · intro h
    exact code.injective (natSet_injective (numeral_eq h))
  · intro h
    change Numeral memSet (code state) (natSet (code c.state))
    exact h.symm ▸ numeral_natSet _

theorem missingBinaryRow_iff (code : Q ↪ Nat) (table : Transition Q) (z : Zipper Q) :
    MissingBinaryRow memSet code table (encodeZipper code z) ↔ table z.state z.head = none := by
  change (∃ q b tail, table q b = none ∧ Numeral memSet (code q) (natSet (code z.state)) ∧
    BitCons memSet b tail (natSet (TapeEncoding.packHalf z.project.tape.right₀))) ↔ _
  constructor
  · rintro ⟨q, b, tail, ht, hq, hb⟩
    have eqState := code.injective (natSet_injective (numeral_eq hq))
    have eqBit : b = z.head :=
      (bitCons_packHalf_iff z.project.tape.right₀ b).mp ⟨tail, hb⟩
    exact eqState.symm ▸ eqBit ▸ ht
  · intro ht
    obtain ⟨tail, hb⟩ := (bitCons_packHalf_iff z.project.tape.right₀ z.head).mpr rfl
    exact ⟨z.state, z.head, tail, ht, numeral_natSet _, hb⟩

/-- Connect caller-supplied endpoint templates to a run from a specified zipper.
The interpretation of the initial template is only constrained at time zero. -/
theorem eval_binaryHistory_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (initial : Nat → Levels → SetFormula) (terminal : Levels → SetFormula)
    (initialScope : ∀ {d z c}, z < d → inScope d c → Scoped d (initial z c))
    (terminalScope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    (valuation : Nat → ZFSet.{0})
    (starts : ZFSet.{0} → Internal.Configuration ZFSet.{0} → Prop)
    (stops : Internal.Configuration ZFSet.{0} → Prop)
    (initialSemantics : ∀ {d z c env default}, z < d → inScope d c →
      (holds memSet (initial z c) d env default ↔ starts (env z) (levelValue env c)))
    (terminalSemantics : ∀ {d c env default}, inScope d c →
      (holds memSet (terminal c) d env default ↔ stops (levelValue env c)))
    (atZero : ∀ z c, Empty memSet z → (starts z c ↔ c = encodeZipper encoding.code start)) :
    eval memSet (binaryHistory encoding.states encoding.code table initial terminal 0) valuation ↔
      ∃ n z, Zipper.run table start n = some z ∧ stops (encodeZipper encoding.code z) :=
  (eval_binaryHistory encoding.states encoding.code table encoding.covers initial terminal
    initialScope terminalScope memSet valuation starts stops initialSemantics terminalSemantics).trans
    ((haltingHistory_congr memSet atZero (fun _ => Iff.rfl)).trans
      (haltingHistory_iff_run encoding.code table start stops))

theorem eval_binaryObservation_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (terminal : Levels → SetFormula)
    (scope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    (valuation : Nat → ZFSet.{0}) (stops : Internal.Configuration ZFSet.{0} → Prop)
    (semantics : ∀ {d c env default}, inScope d c →
      (holds memSet (terminal c) d env default ↔ stops (levelValue env c))) :
    eval memSet (binaryObservation encoding table start terminal) valuation ↔
      ∃ n z, Zipper.run table start n = some z ∧ stops (encodeZipper encoding.code z) :=
  eval_binaryHistory_iff_run encoding table start _ terminal
    (fun _ hc => scope_zipperStart encoding.code start hc) scope valuation _ stops
    (fun _ hc => holds_zipperStart encoding.code start hc) semantics
    (fun _ c _ => zipperStart_iff encoding.code start c)

theorem eval_binaryObservation_iff_execute (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (terminal : Levels → SetFormula)
    (scope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    (valuation : Nat → ZFSet.{0}) (stops : Internal.Configuration ZFSet.{0} → Prop)
    (semantics : ∀ {d c env default}, inScope d c →
      (holds memSet (terminal c) d env default ↔ stops (levelValue env c))) :
    eval memSet (binaryObservation encoding table start terminal) valuation ↔
      ∃ n c, execute table start.project n = some c ∧ stops (encodeConfiguration encoding.code c) := by
  rw [eval_binaryObservation_iff_run encoding table start terminal scope valuation stops semantics]
  constructor
  · rintro ⟨n, z, run, stop⟩
    refine ⟨n, z.project, ?_, stop⟩
    rw [← Zipper.run_project, run]
    rfl
  · rintro ⟨n, c, run, stop⟩
    rw [← Zipper.run_project] at run
    cases h : Zipper.run table start n with
    | none => simp [h] at run
    | some z =>
      have eq : z.project = c := Option.some.inj (by simpa only [h, Option.map_some] using run)
      subst c
      exact ⟨n, z, h, stop⟩

theorem eval_observeState_iff_execute (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (state : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation encoding table start (observeState encoding.code state)) valuation ↔
      ∃ n c, execute table start.project n = some c ∧ c.state = state := by
  rw [eval_binaryObservation_iff_execute encoding table start _
    (scope_observeState encoding.code state) valuation _ (holds_observeState encoding.code state)]
  simp only [stateObservation_iff]

theorem eval_binaryObservation_missingRow_iff_run (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation encoding table start
        (missingRowFormula encoding.states encoding.code table)) valuation ↔
      ∃ n z, Zipper.run table start n = some z ∧ table z.state z.head = none := by
  rw [eval_binaryObservation_iff_run encoding table start _
    (scope_missingRowFormula encoding.states encoding.code table) valuation _
    (holds_missingRowFormula encoding.states encoding.code table encoding.covers)]
  simp only [missingBinaryRow_iff]

end Turing.SetTheory.Standard

namespace Turing.Theory.ZF.Standard
export Turing.SetTheory.Standard (
  blankStart_iff zipperStart_iff stateObservation_iff missingBinaryRow_iff
  eval_binaryHistory_iff_run eval_binaryObservation_iff_run
  eval_binaryObservation_iff_execute eval_observeState_iff_execute
  eval_binaryObservation_missingRow_iff_run)
end Turing.Theory.ZF.Standard
