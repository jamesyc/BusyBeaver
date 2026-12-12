module
public import Turing.Machine.Packed.SymbolicExecution

public import Turing.Logic.PackedHaltingFormula
public import Turing.Machine.Packed
public import Turing.Machine.Simulation
public import Turing.SetTheory.BinaryHalting

open Turing.Logic.Membership

/-! Interpret the packed-machine halting sentence in the standard set hierarchy. -/

@[expose] public section

namespace Turing.SetTheory.Standard

open Turing.Logic.FirstOrder
open Turing.Logic.Membership.UncheckedSetFormula
open Turing.Machine
open Turing.Machine.Packed

variable {format : RowFormat}

/-- The generated sentence and the packed run agree on eventual absence. -/
theorem eval_packedHalting_iff_run_none (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHalting m start) valuation ↔
      ∃ n, Turing.PartialRun.advance (Turing.Machine.Packed.step m) ⟨start, 0, 0⟩ n = none := by
  rw [packedHalting, eval_binaryHalting_iff_execute]
  let c := (Binary.Zipper.blank (startLabel m start)).project
  change (∃ n, Turing.PartialRun.advance (Binary.step (symbolicTable m start)) c n = none) ↔ _
  have startPacked : Correspondence.packConfiguration (forgetLabel c) = ⟨start, 0, 0⟩ := rfl
  simp only [← startPacked, ← run_symbolicTable m start c, Option.map_eq_none_iff]

theorem eval_packedHalting_iff_halts (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHalting m start) valuation ↔ Turing.PartialRun.Halts (Turing.Machine.Packed.step m) ⟨start, 0, 0⟩ := by
  rw [eval_packedHalting_iff_run_none]
  exact
    (Turing.PartialRun.halts_iff_exists_none (next := step m) (start := ⟨start, 0, 0⟩)).symm

theorem eval_packedBlankHalting_iff_run (m : Machine format) (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedBlankHalting m) valuation ↔ ∃ n, Turing.PartialRun.advance (Turing.Machine.Packed.step m) blank n = none :=
  eval_packedHalting_iff_run_none m 0 valuation

end Turing.SetTheory.Standard
