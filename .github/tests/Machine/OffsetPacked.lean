module
import Turing.Machine.Offset.Packed

set_option warningAsError true

assert_not_imported Turing.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open Turing.Machine
open Turing.Machine.Offset

-- Two working states use both move directions and both written symbols.
-- State 2 is terminal. This uses a two-state-bit packed format, not the default.
private def packed : Packed.Machine ⟨2⟩ := Packed.Machine.ofLiteral ⟨2⟩ 2 43335
private def offset : Table :=
  Table.ofRows [⟨8, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩]

private theorem converted : Table.fromPacked packed = .ok offset := rfl
private theorem agreement : PackedAgreement packed offset := Table.fromPacked_agrees converted

example (initial : Config) (steps : Nat) :
    (Turing.PartialRun.advance (Turing.Machine.Offset.step offset) initial steps).map Config.toPacked = Turing.PartialRun.advance (Turing.Machine.Packed.step packed) initial.toPacked steps :=
  agreement.run_map initial steps

example (initial : Config) : Turing.PartialRun.Halts (Turing.Machine.Offset.step offset) initial ↔ Turing.PartialRun.Halts (Turing.Machine.Packed.step packed) initial.toPacked :=
  agreement.halts_iff initial

example : step offset ⟨0, 3, 0⟩ = some ⟨1, 7, 0⟩ := by decide
example : step offset ⟨0, 3, 1⟩ = some ⟨1, 1, 1⟩ := by decide
example : Turing.PartialRun.Halts (Turing.Machine.Offset.step offset) ⟨0, 0, 0⟩ := ⟨2, ⟨2, 2, 0⟩, by decide, by decide⟩

-- Offset zero is an absent row. Its offset also excludes the largest packed action.
example : Row.toPacked ⟨0, by decide⟩ = none := by decide
example : Row.fromPacked ⟨511, true, true⟩ = none := by decide
example : (Row.fromPacked ⟨511, false, true⟩).map Fin.val = some 2047 := by decide
example : Row.toPacked ⟨2047, by decide⟩ = some ⟨511, false, true⟩ := by decide
example : Table.fromPackedRows [⟨0, false, false⟩, ⟨511, true, true⟩] =
    .error ⟨1, ⟨511, true, true⟩⟩ := rfl

example (actions : List Packed.Row) (encoded : Table.fromPackedRows actions = .ok offset)
    (i : Nat) (inRange : i < actions.length) :
    digit offset i = transitionCode actions[i].write actions[i].right actions[i].next :=
  Table.fromPackedRows_lookup encoded i inRange

-- A hole inside the active region does not meet the agreement contract.
example : ¬PackedAgreement packed (Table.ofBits 0) := by
  intro compatible
  have invalid := compatible.active 0 (by decide) false
  change 0 = 8 at invalid
  contradiction

-- An offset transition beyond the packed terminal boundary is also rejected.
private def extraRow : Table :=
  Table.ofRows [⟨8, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨1, by decide⟩]
example : ¬PackedAgreement packed extraRow := by
  intro compatible
  have invalid := compatible.terminal 2 (by decide) false
  change 1 = 0 at invalid
  contradiction
