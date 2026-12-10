module

public import Turing.SetTheory.BinaryObservation

/-! The generated blank-tape sentence agrees with binary execution in the
cumulative set hierarchy. -/

@[expose] public section

namespace Turing.SetTheory.Standard

open Turing.Logic.FirstOrder
open Turing.Logic.FirstOrder.SetFormula
open Turing.Machine.Binary
open Turing.SetTheory.Arithmetic

variable {Q : Type} (code : Q ↪ Nat) (table : Transition Q)

/-- A model-internal blank-tape history exists precisely when a finite
executable run reaches its undefined transition. -/
theorem blankHaltingHistory_iff_run (start : Q) :
    HaltingHistory memSet (BinaryStep memSet code table)
        (BlankStart memSet (code start)) (MissingBinaryRow memSet code table) ↔
      ∃ n z, Zipper.run table (Zipper.blank start) n = some z ∧ table z.state z.head = none := by
  have endpoints :
      HaltingHistory memSet (BinaryStep memSet code table)
          (BlankStart memSet (code start)) (MissingBinaryRow memSet code table) ↔
        HaltingHistory memSet (BinaryStep memSet code table)
          (fun _ c => c = encodeZipper code (Zipper.blank start)) (MissingBinaryRow memSet code table) :=
    haltingHistory_congr memSet (fun _ c hz => blankStart_iff code start hz c) (fun _ => Iff.rfl)
  simpa only [missingBinaryRow_iff code table] using
    endpoints.trans (haltingHistory_iff_run code table (Zipper.blank start) (MissingBinaryRow memSet code table))

theorem eval_binaryHalting_iff_run (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n z, Zipper.run table (Zipper.blank start) n = some z ∧ table z.state z.head = none :=
  (eval_binaryHalting labels table start memSet valuation).trans
    (blankHaltingHistory_iff_run labels.code table start)

/-- The generated sentence is true iff execution from the blank tape
eventually has no configuration. -/
theorem eval_binaryHalting_iff_halts (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n, Zipper.run table (Zipper.blank start) n = none := by
  rw [eval_binaryHalting_iff_run labels table]
  constructor
  · rintro ⟨n, z, run, missing⟩
    exact ⟨n + 1, (Turing.PartialRun.none_iff ..).mpr
      ⟨n, Nat.lt_succ_self n, z, run, Option.map_eq_none_iff.mpr missing⟩⟩
  · rintro ⟨n, halted⟩
    obtain ⟨m, _, z, run, missing⟩ := (Turing.PartialRun.none_iff ..).mp halted
    exact ⟨m, z, run, Option.map_eq_none_iff.mp missing⟩

theorem eval_finBinaryHalting_iff_halts {n : Nat} (table : Transition (Fin n))
    (start : Fin n) (valuation : Nat → ZFSet.{0}) :
    eval memSet (finBinaryHalting table start) valuation ↔
      ∃ k, Zipper.run table (Zipper.blank start) k = none :=
  eval_binaryHalting_iff_halts (.fin n) table start valuation

/-- The generated sentence is true iff the native binary execution stops. -/
theorem eval_binaryHalting_iff_execute (labels : StateEncoding Q) (table : Transition Q)
    (start : Q) (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryHalting labels table start) valuation ↔
      ∃ n, execute table (Zipper.blank start).project n = none := by
  rw [eval_binaryHalting_iff_halts labels table]
  simp only [← Zipper.run_project, Option.map_eq_none_iff]

theorem eval_finBinaryHalting_iff_execute {n : Nat} (table : Transition (Fin n))
    (start : Fin n) (valuation : Nat → ZFSet.{0}) :
    eval memSet (finBinaryHalting table start) valuation ↔
      ∃ k, execute table (Zipper.blank start).project k = none :=
  eval_binaryHalting_iff_execute (.fin n) table start valuation

end Turing.SetTheory.Standard

namespace Turing.Theory.ZF.Standard
export Turing.SetTheory.Standard (
  blankHaltingHistory_iff_run eval_binaryHalting_iff_run eval_binaryHalting_iff_halts
  eval_finBinaryHalting_iff_halts eval_binaryHalting_iff_execute
  eval_finBinaryHalting_iff_execute)
end Turing.Theory.ZF.Standard
