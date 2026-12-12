module
import Turing.Machine.Packed.Table
import Turing.SetTheory.BinaryHalting
import Turing.SetTheory.PackedHalting

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I3.NamedModels

open Turing.Logic.FirstOrder
open Turing.SetTheory.Standard
open Turing.Machine.Binary

-- Start at state 1, write a mark, move right, and return to read that mark.
-- State 0 has an action on false and halts only on true.
private def twoState : Transition (Fin 2) := fun q b =>
  if q = 1 then some (Action.checked true .right 0) else
  if b then none else some (Action.checked false .left 0)

-- Check a transcribed start number before constructing the label, too.
private def start : Fin 2 := ⟨1, by decide⟩

example (v : Nat → ZFSet.{0}) : eval memSet (binaryHaltingSentence (.fin 2) twoState start).formula v := by
  exact (eval_finBinaryHalting_iff_execute _ _ _).mpr ⟨3, rfl⟩

-- For packed input, supply the target width, working state count, and row bits.
open Turing.Machine.Packed

private def packed : Machine ⟨10⟩ := (Machine.ofCanonicalLiteral ⟨10⟩ 1 2049 (by decide)).val

example (v : Nat → ZFSet.{0}) :
    eval memSet (packedHaltingSentence packed).formula v ↔
      ∃ n, Turing.PartialRun.advance (Turing.Machine.Packed.step packed) blank n = none :=
  eval_packedBlankHalting_iff_run packed v
