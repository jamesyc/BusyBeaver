module

public import Turing.Logic.PackedHaltingFormula
public import Turing.Machine.Packed.Simulation
public import Turing.SetTheory.BinaryHalting

/-! Interpret the packed-machine halting sentence in the standard set hierarchy. -/

@[expose] public section

namespace Turing.SetTheory.Standard

open Turing.Logic.FirstOrder
open Turing.Logic.FirstOrder.SetFormula
open Turing.Machine
open Turing.Machine.Packed

variable {format : RowFormat}

/-- The generated sentence and the packed run agree on eventual absence. -/
theorem eval_packedHalting_iff_run_none (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHalting m start) valuation ↔
      ∃ n, run m n ⟨start, 0, 0⟩ = none := by
  rw [packedHalting, eval_binaryHalting_iff_execute]
  let c := (Binary.Zipper.blank (startLabel m start)).project
  change (∃ n, Binary.execute (symbolicTable m start) c n = none) ↔ _
  have startPacked : Correspondence.packConfiguration (forgetLabel c) = ⟨start, 0, 0⟩ := rfl
  simp only [← startPacked, ← run_symbolicTable m start c, Option.map_eq_none_iff]

theorem eval_packedHalting_iff_halts (m : Machine format) (start : Nat)
    (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedHalting m start) valuation ↔ HaltsFrom m ⟨start, 0, 0⟩ := by
  rw [eval_packedHalting_iff_run_none]
  simpa only [HaltsFrom, Turing.PartialRun.Halts, run_eq_advance] using
    (Turing.PartialRun.halts_iff_exists_none (next := step m) (start := ⟨start, 0, 0⟩)).symm

theorem eval_packedBlankHalting_iff_run (m : Machine format) (valuation : Nat → ZFSet.{0}) :
    eval memSet (packedBlankHalting m) valuation ↔ ∃ n, run m n blank = none :=
  eval_packedHalting_iff_run_none m 0 valuation

end Turing.SetTheory.Standard

namespace Turing.Theory.ZF.Standard
export Turing.SetTheory.Standard (
  eval_packedHalting_iff_run_none eval_packedHalting_iff_halts
  eval_packedBlankHalting_iff_run)
end Turing.Theory.ZF.Standard
